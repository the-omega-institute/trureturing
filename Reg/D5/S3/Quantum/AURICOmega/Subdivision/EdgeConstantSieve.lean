import D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Reg.Support.UniverseSingleReadout
import Reg.Support.FieldLift

/-!
Four-slot registrations of the five public theorems of `EdgeConstantSieve`, one realized from the
source statement for each theorem.

* `edgeVertex_zero_iff` (`Origin`): the constant `(0 : F)` read as the zero of a zero structure;
  parameters the field `F` with its field structure, state a zero structure on `F` (in the
  statement, the one the field structure induces). Rejected reading: the one of the field, refuted
  over the lifted rationals at `t = 2`, a vertex of the constant `1` that is neither `0` nor `1`.
* `isIntegral_sub_smul_of_edgeVertex` (`Coefficient`): the coefficient `a - b` of the conclusion;
  parameters the ring `R` and `a`, state `b`. Rejected reading `a + b`, refuted for the lifted
  integers in the lifted rationals at `lam = 1/3`, `t = 1`, `(a, b) = (1, 1)`: `2/3` is not
  integral.
* `sieve_of_isIntegral` (`Point`): the evaluation at `2` of the reverse of the minimal polynomial;
  parameter the ring `R`, state a polynomial. Rejected reading: the evaluation at `3`, refuted for
  the lifted integers in the lifted rationals at `lam = t = 1`, `(a, b) = (1, 1)`: the minimal
  polynomial `X - 1` has reverse `1 - X`, which is `-2` at `3`, and `1` is not in the ideal
  `(-2, 2)`.
* `reverse_eval_two_of_residues` (`Residue`) and `eq_of_edgeVertex_two_of_residues`
  (`Classification`): the divisor `(p : ℤ)` of the residue hypothesis, state `p`. Rejected reading:
  the divisor `1`, which makes the hypothesis hold at every constant with `q = 1`; refuted over the
  lifted rationals at `lam = -3`, which is integral with minimal polynomial `X + 3`, whose reverse
  `1 + 3 X` has value `7` at `2`. For `Classification`, `2` is also a vertex (the left step of the
  right step `2/3` of `1`), and `-3` satisfies none of the three equations.

The continuation of every registration is `.unknown`.
-/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

universe u v

open Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision (Q)

/-! ### Witness fields -/

/-- The integers lifted to the universe `u`. -/
private abbrev Z := ULift.{u} ℤ

/-- The lifted integers embed in the lifted rationals. -/
private instance intAlgebra : Algebra Z.{u} Q.{v} :=
  ((ULift.ringEquiv : Q.{v} ≃+* ℚ).symm.toRingHom.comp
    ((Int.castRingHom ℚ).comp (ULift.ringEquiv : Z.{u} ≃+* ℤ).toRingHom)).toAlgebra

private theorem intAlgebra_injective : Function.Injective (algebraMap Z.{u} Q.{v}) := by
  intro x y h
  exact ULift.ext (Int.cast_injective (congrArg ULift.down h : ((x.down : ℤ) : ℚ) = y.down))

private instance : IsDomain Z.{u} :=
  Function.Injective.isDomain (ULift.ringEquiv : Z.{u} ≃+* ℤ) ULift.ringEquiv.injective

private instance : IsIntegrallyClosed Z.{u} :=
  IsIntegrallyClosed.of_equiv (ULift.ringEquiv : Z.{u} ≃+* ℤ).symm

private instance : @Module.IsTorsionFree Z.{u} Q.{v} _ _ Algebra.toModule where
  isSMulRegular r hr x y hxy := by
    have h0 : algebraMap Z.{u} Q.{v} r ≠ 0 := fun h0 =>
      hr.ne_zero (intAlgebra_injective (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ h0 hxy

/-- An element of the lifted rationals integral over the lifted integers is an integer. -/
private theorem exists_int_of_isIntegral {x : ℚ} (hx : IsIntegral Z.{u} (ULift.up.{v} x)) :
    ∃ n : ℤ, (n : ℚ) = x := by
  have h := hx.map_of_comp_eq (ULift.ringEquiv : Z.{u} ≃+* ℤ).toRingHom
    (ULift.ringEquiv : Q.{v} ≃+* ℚ).toRingHom (RingHom.ext fun y => by
      simp [RingHom.algebraMap_toAlgebra])
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨n, (eq_intCast (algebraMap ℤ ℚ) n).symm.trans hn⟩

/-- The reverse of `X - c` takes the value `1 - c x` at `x`. -/
private theorem reverse_X_sub_C_eval {A : Type*} [CommRing A] [Nontrivial A] (c x : A) :
    (X - C c).reverse.eval x = 1 - c * x := by
  rw [eval_eq_sum_range' (n := 2)
    (lt_of_le_of_lt (reverse_natDegree_le _) (by rw [natDegree_X_sub_C]; norm_num))]
  simp [Finset.sum_range_succ, coeff_reverse, revAt, coeff_X, coeff_C]
  ring

/-- The slope `2 = 1 + 1 / 1` is a vertex of the constant `1`. -/
private theorem edgeVertex_one_two : EdgeVertex (1 : Q.{u}) 2 := by
  have h := EdgeVertex.right (EdgeVertex.root (lam := (1 : Q.{u})))
  rwa [div_one, one_add_one_eq_two] at h

/-- The slope `2` is a vertex of the constant `-3`: the right step sends `1` to `2/3`, and the
left step sends `2/3` to `-2 / (1 - 2) = 2`. -/
private theorem edgeVertex_neg_three_two : EdgeVertex (-3 : Q.{u}) 2 := by
  have h := EdgeVertex.left (EdgeVertex.right (EdgeVertex.root (lam := (-3 : Q.{u}))))
  have e : (-3 : Q.{u}) * (1 + 1 / -3) / (1 + -3 * (1 + 1 / -3)) = 2 := by
    apply ULift.ext
    simp only [ULift.add_down, ULift.mul_down, ULift.div_down, ULift.neg_down, ULift.one_down,
      ULift.down_ofNat]
    norm_num
  rwa [e] at h

/-- The minimal polynomial of `-3` over the integers is `X + 3`. -/
private theorem minpoly_neg_three : minpoly ℤ (-3 : Q.{u}) = X - C (-3) := by
  have h := minpoly.eq_X_sub_C_of_algebraMap_inj (B := Q.{u}) (-3 : ℤ)
    (algebraMap ℤ Q.{u}).injective_int
  rwa [map_neg, map_ofNat] at h

/-! ### `edgeVertex_zero_iff`: the constant `0`, read through the zero structure -/

namespace Origin

/-- Parameters: a field. The state is a zero structure on it, the observation its zero. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type u) × Field F) (fun p => Zero p.1)
    (fun p => p.1)

/-- The zero of the zero structure. -/
def actual : Realization family.{u} :=
  realize family (fun _ p z => letI := z; (0 : p.1)) (fun e => nomatch e)

/-- The one of the field. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p _ => letI := p.2; (1 : p.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {F : Type u} [field : Field F] {t : F},
    EdgeVertex (r.readout () ⟨F, field⟩ (@MulZeroClass.toZero F (@instMulZeroClassOfSemiring F
      (@CommSemiring.toSemiring F (@Semifield.toCommSemiring F (@Field.toSemifield F field))))))
        t ↔ t = 0 ∨ t = 1

/-- With the constant `1`, the slope `2 = 1 + 1 / 1` is a vertex over the rationals, while
`2 ≠ 0` and `2 ≠ 1`. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  rcases (h (F := Q.{u}) (t := 2)).1 edgeVertex_one_two with h0 | h1
  · exact two_ne_zero h0
  · norm_num at h1

/-- The zero structures with zero `0` and with zero `1` give `0` and `1`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  change (0 : Q.{u}) ≠ 1
  exact zero_ne_one

def source : Registration arena.{u} (type_of% @edgeVertex_zero_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeVertex_zero_iff.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_zero_iff.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.edgeVertex_zero_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.Origin.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} (fun _ p z => letI := z; (0 : p.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Origin

/-! ### `isIntegral_sub_smul_of_edgeVertex`: the coefficient `a - b` of the conclusion -/

namespace Coefficient

/-- Parameters: a commutative ring and an element `a`. The state is an element `b`, the
observation the difference `a - b`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((R : Type u) × (_ : CommRing R) × R)
    (fun p => p.1) (fun p => p.1)

/-- The difference `a - b`. -/
def actual : Realization family.{u} :=
  realize family (fun _ p b => letI := p.2.1; p.2.2 - b) (fun e => nomatch e)

/-- The sum `a + b`. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p b => letI := p.2.1; p.2.2 + b) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {R : Type u} {F : Type v} [ring : CommRing R] [Field F] [Algebra R F] {lam t : F},
    EdgeVertex lam t → ∀ {a b : R}, algebraMap R F b * t = algebraMap R F a →
      IsIntegral R (r.readout () ⟨R, ring, a⟩ b • lam)

/-- With the sum, the lifted integers in the lifted rationals at `lam = 1/3`, `t = 1` and
`(a, b) = (1, 1)` give the coefficient `2`, while `2 • (1/3) = 2/3` is not integral. -/
private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := by
  intro h
  have hint := h (R := Z.{u}) (F := Q.{v}) (lam := ULift.up (1 / 3)) (t := 1) EdgeVertex.root
    (a := 1) (b := 1) (by rw [mul_one])
  change IsIntegral Z.{u} (((1 : Z.{u}) + 1) • (ULift.up (1 / 3) : Q.{v})) at hint
  have e : ((1 : Z.{u}) + 1) • (ULift.up (1 / 3) : Q.{v}) = ULift.up (2 / 3) := by
    apply ULift.ext
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    norm_num
  rw [e] at hint
  obtain ⟨n, hn⟩ := exists_int_of_isIntegral hint
  have h3 : ((3 * n : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by push_cast; rw [hn]; norm_num
  have h3' : 3 * n = 2 := by exact_mod_cast h3
  omega

/-- Over the lifted integers at `a = 0`, the states `0` and `1` give `0` and `-1`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Z.{u}, inferInstance, 0⟩, 0, 1, ?_⟩
  change (0 : Z.{u}) - 0 ≠ 0 - 1
  simp

def source : Registration arena.{u, v} (type_of% @isIntegral_sub_smul_of_edgeVertex.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isIntegral_sub_smul_of_edgeVertex.{u, v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isIntegral_sub_smul_of_edgeVertex.{u, v}) (Realization family.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
      "isIntegral_sub_smul_of_edgeVertex")
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.Coefficient.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} (fun _ p b => letI := p.2.1; p.2.2 - b)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
    definition := none
    coordinates := #[0, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coefficient

/-! ### `sieve_of_isIntegral`: the evaluation point `2` of the reverse -/

namespace Point

/-- Parameters: a commutative ring. The state is a polynomial `q` over it, the observation the
value `q(2)`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((R : Type u) × CommRing R)
    (fun p => @Polynomial p.1 (@CommSemiring.toSemiring p.1 (@CommRing.toCommSemiring p.1 p.2)))
    (fun p => p.1)

/-- The evaluation at `2`. -/
def actual : Realization family.{u} :=
  realize family (fun _ p q => letI := p.2; q.eval 2) (fun e => nomatch e)

/-- The evaluation at `3`. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p q => letI := p.2; q.eval 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {R : Type u} {F : Type v} [ring : CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [Module.IsTorsionFree R F] {lam t : F}, IsIntegral R lam →
      EdgeVertex lam t → ∀ {a b : R}, algebraMap R F b * t = algebraMap R F a →
        ((minpoly R lam).eval (-1) ∣ a - b ∨ (minpoly R lam).eval (-1) ∣ b ∨
            (minpoly R lam).eval (-1) ∣ a) ∧
          ∃ u v : R, u * r.readout () ⟨R, ring⟩ (minpoly R lam).reverse + v * (a + b) = a

/-- With the point `3`, the lifted integers in the lifted rationals at `lam = t = 1` and
`(a, b) = (1, 1)` give the minimal polynomial `X - 1`, whose reverse `1 - X` is `-2` at `3`,
and `1` is not in the ideal `(-2, 2)`: every `-2 u + 2 v` is even. -/
private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := by
  intro h
  have hm : minpoly Z.{u} (1 : Q.{v}) = X - C 1 := by
    have h1 := minpoly.eq_X_sub_C_of_algebraMap_inj (B := Q.{v}) (1 : Z.{u})
      intAlgebra_injective
    rwa [map_one] at h1
  obtain ⟨x, y, hxy⟩ := (h (R := Z.{u}) (F := Q.{v}) (lam := 1) (t := 1) isIntegral_one
    EdgeVertex.root (a := 1) (b := 1) (by rw [mul_one])).2
  change x * (minpoly Z.{u} (1 : Q.{v})).reverse.eval 3 + y * (1 + 1) = 1 at hxy
  rw [hm, reverse_X_sub_C_eval] at hxy
  have h3 := congrArg (ULift.ringEquiv : Z.{u} ≃+* ℤ) hxy
  simp only [map_add, map_mul, map_sub, map_one, map_ofNat] at h3
  omega

/-- The polynomials `0` and `1` give `0` and `1`. -/
private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨Z.{u}, inferInstance⟩, 0, 1, ?_⟩
  change (0 : Z.{u}[X]).eval 2 ≠ (1 : Z.{u}[X]).eval 2
  simp

def source : Registration arena.{u, v} (type_of% @sieve_of_isIntegral.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sieve_of_isIntegral.{u, v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sieve_of_isIntegral.{u, v}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.sieve_of_isIntegral.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.Point.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} (fun _ p q => letI := p.2; q.eval 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "body", "arg", "body", "fn", "arg",
        "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Point

/-! ### The divisor `(p : ℤ)` of the residue hypothesis -/

/-- Parameter: none. The state is a natural number `p`, the observation the integer `(p : ℤ)`. -/
abbrev residueFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ)

/-- The cast of `p`. -/
def residueActual : Realization residueFamily :=
  realize residueFamily (fun _ _ p => (p : ℤ)) (fun e => nomatch e)

/-- The integer `1` for every `p`. -/
private def residueRejected : Realization residueFamily :=
  realize residueFamily (fun _ _ _ => 1) (fun e => nomatch e)

/-- With the divisor `1`, the residue hypothesis holds at every constant with the vertex `1`. -/
private theorem residueRejected_holds {F : Type u} [Field F] (lam : F) :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q : ℚ, EdgeVertex lam (q : F) ∧ residueRejected.readout () () p ∣ q.num + q.den :=
  fun _ _ _ => ⟨1, by rw [Rat.cast_one]; exact EdgeVertex.root, one_dvd _⟩

/-- The naturals `0` and `1` give the integers `0` and `1`. -/
private theorem residueDependence : ObservationalDependence residueFamily residueActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ((0 : ℕ) : ℤ) ≠ ((1 : ℕ) : ℤ)
  decide

namespace Residue

private abbrev arena : Arena where
  signature := residueFamily
  Law r := ∀ {F : Type u} [Field F] [CharZero F] {lam : F}, IsIntegral ℤ lam →
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q : ℚ, EdgeVertex lam (q : F) ∧ r.readout () () p ∣ q.num + q.den) →
      (minpoly ℤ lam).reverse.eval 2 = 1 ∨ (minpoly ℤ lam).reverse.eval 2 = -1

/-- With the divisor `1`, the lifted rationals at `lam = -3` give a contradiction: `-3` is
integral, the minimal polynomial is `X + 3`, and its reverse `1 + 3 X` is `7` at `2`. -/
private theorem rejected_law : ¬ arena.{u}.Law residueRejected := by
  intro h
  have hint : IsIntegral ℤ (-3 : Q.{u}) := by
    have h0 := isIntegral_algebraMap (R := ℤ) (A := Q.{u}) (x := -3)
    rwa [map_neg, map_ofNat] at h0
  have h3 := h (F := Q.{u}) hint (residueRejected_holds _)
  rw [minpoly_neg_three, reverse_X_sub_C_eval] at h3
  norm_num at h3

def source : Registration arena.{u} (type_of% @reverse_eval_two_of_residues.{u}) where
  actual := residueActual
  bridge := Iff.rfl
  variation := ⟨@reverse_eval_two_of_residues.{u}, residueRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law residueActual
    residueRejected rejected_law
  dependence := residueDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reverse_eval_two_of_residues.{u}) (Realization residueFamily) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
      "reverse_eval_two_of_residues")
    "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.Residue.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize residueFamily (fun _ _ p => (p : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body", "body", "arg",
        "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Residue

/-! ### `eq_of_edgeVertex_two_of_residues`: the divisor `(p : ℤ)` of the residue hypothesis -/

namespace Classification

private abbrev arena : Arena where
  signature := residueFamily
  Law r := ∀ {F : Type u} [Field F] [CharZero F] {lam : F} {M : ℤ[X]}, M ≠ 0 →
    M.natDegree ≤ 2 → aeval lam M = 0 → EdgeVertex lam 2 →
      (∀ p : ℕ, p.Prime → p ≠ 2 →
        ∃ q : ℚ, EdgeVertex lam (q : F) ∧ r.readout () () p ∣ q.num + q.den) →
        lam = 1 ∨ lam ^ 2 + lam = 1 ∨ lam ^ 2 + 2 * lam = 1

/-- With the divisor `1`, the lifted rationals at `lam = -3`, a root of `X + 3`, give a
contradiction: `2` is a vertex, while `-3 ≠ 1`, `9 - 3 ≠ 1` and `9 - 6 ≠ 1`. -/
private theorem rejected_law : ¬ arena.{u}.Law residueRejected := by
  intro h
  have hroot : aeval (-3 : Q.{u}) (X - C (-3) : ℤ[X]) = 0 := by
    rw [map_sub, aeval_X, aeval_C, map_neg, map_ofNat, sub_self]
  rcases h (F := Q.{u}) (X_sub_C_ne_zero _) (by rw [natDegree_X_sub_C]; norm_num) hroot
    edgeVertex_neg_three_two (residueRejected_holds _) with h1 | h1 | h1 <;> norm_num at h1

def source : Registration arena.{u} (type_of% @eq_of_edgeVertex_two_of_residues.{u}) where
  actual := residueActual
  bridge := Iff.rfl
  variation := ⟨@eq_of_edgeVertex_two_of_residues.{u}, residueRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law residueActual
    residueRejected rejected_law
  dependence := residueDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eq_of_edgeVertex_two_of_residues.{u}) (Realization residueFamily) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
      "eq_of_edgeVertex_two_of_residues")
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve.Classification.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize residueFamily (fun _ _ p => (p : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "domain",
        "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Classification

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeConstantSieve
