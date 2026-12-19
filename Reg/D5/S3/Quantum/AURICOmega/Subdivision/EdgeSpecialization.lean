import D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.FieldLift

/-! Source-realized audits of the specialization theorem and of the classification at the golden
constant in positive characteristic. The registration of `edgeVertex_of_specialization` reads the
constant `lam` on the left of the equation `lam = 0` in the hypothesis `lam = 0 → lam₀ = 0` as
itself, an element of the type `F`; the rejected reading puts in its place an element different
from `lam`, chosen by `Classical.epsilon` whenever one exists, which makes the hypothesis hold at
`lam = 0` for every `lam₀`, and fails at `A = ℤ`, `F₀ = ℚ`, `lam₀ = 3`, `F = ZMod 3`, `lam = 0`,
`G = X + 2`, `H = X + 1`: two integer polynomials with equal values at `3` have values at `0`
that agree modulo `3`, `H(0) = 1`, the slope `5 / 4 = G(3) / H(3)` is a vertex with constant `3`,
while `G(0) / H(0) = 2` and the vertices with constant `0` are `0` and `1`. The registration of
`edgeVertex_golden_iff_of_charP` reads the characteristic `p` on the left of the hypothesis
`p ≠ 0` as itself; the rejected reading puts `1` in its place, which admits characteristic zero, and
fails over the reals at `p = 0`, `lam = (sqrt 5 - 1) / 2`, `t = -1 = -1 + 0 * lam`: every vertex
with a positive constant is positive. The integers, rationals, field with three elements and
reals are lifted to every universe. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

universe u v w

/-! ### `edgeVertex_of_specialization`: the constant `lam` of `lam = 0 → lam₀ = 0` -/

namespace Nonzero

/-- The integers, lifted. -/
private abbrev Z := ULift.{u} ℤ

/-- The algebra structure of a commutative ring over the lifted integers, through the cast of
integers. -/
private instance castAlgebra (K : Type w) [CommRing K] : Algebra Z.{u} K :=
  ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom).toAlgebra

/-- Through the cast algebra, `aeval x N` is the evaluation at `x` of the integer polynomial
obtained by lowering the coefficients of `N`. -/
private theorem aeval_cast {K : Type w} [CommRing K] (x : K) (N : Z.{u}[X]) :
    aeval x N = (N.map ULift.ringEquiv.toRingHom).eval₂ (Int.castRingHom K) x := by
  rw [aeval_def, eval₂_map]
  rfl

/-- At the constant `0` every vertex is `0` or `1`. -/
private theorem edgeVertex_zero {K : Type w} [Field K] {t : K} (ht : EdgeVertex (0 : K) t) :
    t = 0 ∨ t = 1 := by
  induction ht with
  | root => exact Or.inr rfl
  | left _ _ => left; simp
  | right _ _ => right; simp

/-- Parameters: a type. The state is an element of the type, the observation the element
itself. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type w) (fun F => F) (fun F => F)

/-- The element itself. -/
def actual : Realization family.{w} :=
  realize family (fun _ _ x => x) (fun e => nomatch e)

/-- An element different from the given one, whenever one exists. -/
private def rejected : Realization family.{w} :=
  realize family (fun _ F x => @Classical.epsilon F ⟨x⟩ (fun y => y ≠ x)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := family.{w}
  Law r := ∀ {A : Type u} {F₀ : Type v} {F : Type w} [CommSemiring A] [Field F₀] [Field F]
    [Algebra A F₀] [Algebra A F] {lam₀ : F₀} {lam : F}, (r.readout () F lam = 0 → lam₀ = 0) →
    (∀ N₁ N₂ : A[X], aeval lam₀ N₁ = aeval lam₀ N₂ → aeval lam N₁ = aeval lam N₂) →
    ∀ {G H : A[X]}, aeval lam G ≠ 0 ∨ aeval lam H ≠ 0 →
      EdgeVertex lam₀ (aeval lam₀ G / aeval lam₀ H) → EdgeVertex lam (aeval lam G / aeval lam H)

/-- With an element different from `lam` in place of `lam`, the data `A = ℤ`, `F₀ = ℚ`,
`lam₀ = 3`, `F = ZMod 3`, `lam = 0`, `G = X + 2`, `H = X + 1` give a contradiction: that element
is nonzero, so the hypothesis on it holds; two integer polynomials with equal values at `3` have
values at `0` that agree modulo `3`; `H(0) = 1`; the slope `5 / 4` is a vertex with constant `3`,
while `G(0) / H(0) = 2` is neither `0` nor `1`. -/
private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected.{w} := by
  intro h
  have hker0 : ∀ N : Z.{u}[X], aeval (3 : ULift.{v} ℚ) N = 0 →
      aeval (0 : ULift.{w} (ZMod 3)) N = 0 := by
    intro N hN
    rw [aeval_cast] at hN ⊢
    set P := N.map ULift.ringEquiv.toRingHom
    have h3 : (3 : ULift.{v} ℚ) = Int.castRingHom (ULift.{v} ℚ) 3 := by simp
    rw [h3, eval₂_at_apply] at hN
    have hP3 : P.eval 3 = 0 := by
      have := congrArg ULift.down hN
      simp only [eq_intCast, ULift.down_intCast, ULift.zero_down] at this
      exact_mod_cast this
    have hd := sub_dvd_eval_sub 3 0 P
    rw [hP3, sub_zero, zero_sub, dvd_neg] at hd
    obtain ⟨k, hk⟩ := hd
    have h30 : ((3 : ℤ) : ULift.{w} (ZMod 3)) = 0 :=
      ULift.ext (by simp only [ULift.down_intCast, ULift.zero_down]; decide)
    rw [eval₂_at_zero, coeff_zero_eq_eval_zero, hk, eq_intCast, Int.cast_mul, h30, zero_mul]
  have hker : ∀ N₁ N₂ : Z.{u}[X], aeval (3 : ULift.{v} ℚ) N₁ = aeval (3 : ULift.{v} ℚ) N₂ →
      aeval (0 : ULift.{w} (ZMod 3)) N₁ = aeval (0 : ULift.{w} (ZMod 3)) N₂ := by
    intro N₁ N₂ hN
    have := hker0 (N₁ - N₂) (by rw [map_sub, hN, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  have hne : rejected.readout () (ULift.{w} (ZMod 3)) 0 ≠ (0 : ULift.{w} (ZMod 3)) :=
    Classical.epsilon_spec (p := fun y : ULift.{w} (ZMod 3) => y ≠ 0) ⟨1, one_ne_zero⟩
  have hH : aeval (0 : ULift.{w} (ZMod 3)) (X + 1 : Z.{u}[X]) ≠ 0 := by simp
  have hv : EdgeVertex (3 : ULift.{v} ℚ) (aeval (3 : ULift.{v} ℚ) (X + 2 : Z.{u}[X]) /
      aeval (3 : ULift.{v} ℚ) (X + 1 : Z.{u}[X])) := by
    have h1 := EdgeVertex.right (EdgeVertex.left (EdgeVertex.root (lam := (3 : ULift.{v} ℚ))))
    convert h1 using 1
    apply ULift.ext
    simp only [map_add, aeval_X, map_one, map_ofNat, ULift.div_down, ULift.add_down,
      ULift.mul_down, ULift.one_down, ULift.down_ofNat]
    norm_num
  have hc := h (fun h0 => absurd h0 hne) hker (Or.inr hH) hv
  simp only [map_add, aeval_X, map_one, map_ofNat, zero_add, div_one] at hc
  rcases edgeVertex_zero hc with h2 | h2
  · exact absurd (congrArg ULift.down h2) (by simp only [ULift.down_ofNat, ULift.zero_down]; decide)
  · exact absurd (congrArg ULift.down h2) (by simp only [ULift.down_ofNat, ULift.one_down]; decide)

/-- Over the lifted rationals the states `0` and `1` give `0` and `1`. -/
private theorem dependence : ObservationalDependence family.{w} actual.{w} := by
  intro _
  refine ⟨ULift.{w} ℚ, 0, 1, ?_⟩
  change (0 : ULift.{w} ℚ) ≠ 1
  exact zero_ne_one

def source : Registration arena.{u, v, w} (type_of% @edgeVertex_of_specialization.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeVertex_of_specialization.{u, v, w}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_of_specialization.{u, v, w}) (Realization family.{w}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization.edgeVertex_of_specialization.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization.Nonzero.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{w} (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "domain", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nonzero

/-! ### `edgeVertex_golden_iff_of_charP`: the characteristic `p` of the hypothesis `p ≠ 0` -/

namespace Characteristic

/-- The order of the lifted reals is that of the reals. -/
private instance liftedRealOrdered : IsStrictOrderedRing (ULift.{u} ℝ) :=
  Function.Injective.isStrictOrderedRing (R := ℝ) ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

/-- The lifted root `(sqrt 5 - 1) / 2` solves `X ^ 2 + X - 1 = 0` in every universe. -/
private theorem lifted_root : (ULift.up.{u} ((Real.sqrt 5 - 1) / 2)) ^ 2 +
    ULift.up.{u} ((Real.sqrt 5 - 1) / 2) = 1 := by
  apply ULift.ext
  simp only [ULift.add_down, ULift.pow_down, ULift.one_down]
  linear_combination Real.goldenRatio_sq

/-- Parameters: none. The state is a natural number, the observation the number itself. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

/-- The number itself. -/
def actual : Realization family :=
  realize family (fun _ _ n => n) (fun e => nomatch e)

/-- The number `1` for every number. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := family
  Law r := ∀ {F : Type u} [Field F] {p : ℕ} [CharP F p], r.readout () () p ≠ 0 →
    ∀ {lam : F}, lam ^ 2 + lam = 1 → ∀ t : F, EdgeVertex lam t ↔ ∃ a b : ℤ, t = a + b * lam

/-- With the number `1`, the reals in characteristic `0` at `lam = (sqrt 5 - 1) / 2` give a
contradiction: `-1 = -1 + 0 * lam` would be a vertex, while every vertex with a positive constant
is positive. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hpos : (0 : ULift.{u} ℝ) < ULift.up ((Real.sqrt 5 - 1) / 2) := by
    show (0 : ℝ) < (Real.sqrt 5 - 1) / 2
    linarith [show (1 : ℝ) < (1 + Real.sqrt 5) / 2 from Real.one_lt_goldenRatio]
  have hne : rejected.readout () () 0 ≠ 0 := by
    change (1 : ℕ) ≠ 0
    exact one_ne_zero
  have hv := (h (F := ULift.{u} ℝ) (p := 0) hne lifted_root (-1)).2 ⟨-1, 0, by simp⟩
  have := pos_of_edgeVertex hpos hv
  exact absurd this (by norm_num)

/-- The numbers `0` and `1` give `0` and `1`. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  exact ⟨(), 0, 1, by simp [actual, realize]⟩

def source : Registration arena.{u} (type_of% @edgeVertex_golden_iff_of_charP.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeVertex_golden_iff_of_charP.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_golden_iff_of_charP.{u}) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization.edgeVertex_golden_iff_of_charP.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization.Characteristic.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Characteristic

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization
