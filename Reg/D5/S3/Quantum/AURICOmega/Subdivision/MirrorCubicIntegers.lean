import D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact

/-! Source-realized audits of the cubic integer module. The classification reads the real
conjugate `σ lam` in the hypothesis that every real conjugate is below `1`; the radius form of the
left half-plane criterion reads the rational start `q` as it enters the mirror-line orbit; the
lemma on roots and embeddings reads the root `y` in the hypothesis that it is a root of the
minimal polynomial. The classification is witnessed by `2 - √2` with the start `28/13`, the
radius form by the multiplier `-2`, and the lemma on roots by `lam = 0` with `y = 1`. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (rhs_ten)
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress (exists_conj_sqrt_two)
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
  (minpoly_lamS polyS_natDegree orbit_start rhs_start)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Polynomial
open scoped Real

universe u

/-! ### `mirrorStep_hits_iff_of_cubic`: the real conjugate -/

namespace Cubic

/-- The constant `0`, which drops the hypothesis on the real conjugates. -/
private def rejected : Realization MirrorLineAddress.Face.family :=
  realize MirrorLineAddress.Face.family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := MirrorLineAddress.Face.family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam → (minpoly ℚ lam).natDegree ≤ 3 →
    (∀ σ : ℚ⟮lam⟯ →+* ℝ, R.readout () lam σ < 1) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- `2 - √2` is a root of the monic `X ^ 2 - 4 X + 2` over `ℤ`. -/
private theorem isIntegral_lamS : IsIntegral ℤ (2 - √2 : ℝ) := by
  refine ⟨X ^ 2 - C 4 * X + C 2, by monicity!, ?_⟩
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, algebraMap_int_eq,
    eq_intCast, Int.cast_ofNat]
  linear_combination h2

/-- With the constant `0`, the multiplier `2 - √2`, an algebraic integer of degree `2` with the
real conjugate `2 + √2`, passes every hypothesis, and `28/13` reaches `2` in five steps while it is
not on the trivial list. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact rhs_start ((h (lam := 2 - √2) isIntegral_lamS
    (by rw [minpoly_lamS, polyS_natDegree]; norm_num)
    (fun _ => by simp [rejected, realize]) (28/13)).1 ⟨5, Or.inr orbit_start⟩)

/-- The inclusion of `ℚ⟮lam⟯` in `ℝ`. -/
private def inclR (lam : ℝ) : ℚ⟮lam⟯ →+* ℝ := (ℚ⟮lam⟯).val.toRingHom

/-- The inclusion and the conjugate embedding of `ℚ⟮√2⟯` send `√2` to different values. -/
private theorem dependence : ObservationalDependence MirrorLineAddress.Face.family
    MirrorLineAddress.Face.actual := by
  intro _
  obtain ⟨σ, hσ⟩ := exists_conj_sqrt_two
  refine ⟨√2, inclR √2, σ, fun he => ?_⟩
  change inclR √2 (AdjoinSimple.gen ℚ (√2 : ℝ)) = σ (AdjoinSimple.gen ℚ (√2 : ℝ)) at he
  have h1 : inclR √2 (AdjoinSimple.gen ℚ (√2 : ℝ)) = √2 := AdjoinSimple.coe_gen ℚ (√2 : ℝ)
  have hpos : (0 : ℝ) < √2 := by positivity
  linarith

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_cubic) where
  actual := MirrorLineAddress.Face.actual
  bridge := by simp only [MirrorLineAddress.Face.actual, realize]
  variation := ⟨by simpa only [arena, MirrorLineAddress.Face.actual, realize] using
      @mirrorStep_hits_iff_of_cubic,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorLineAddress.Face.actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_cubic) (Realization MirrorLineAddress.Face.family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.mirrorStep_hits_iff_of_cubic.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.Cubic.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MirrorLineAddress.Face.family MirrorLineAddress.Face.actual.readout
    MirrorLineAddress.Face.actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cubic

/-! ### `mirrorStep_hits_iff_of_left`: the rational start -/

namespace Left

abbrev arena : Arena where
  signature := MirrorConjugateDisc.Ray.family
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ),
    (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0 →
    1 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ < 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant start `1`, the multiplier `-2` and the real embedding: `y = -2` passes
`-2 ≤ 0` and `1 + 4 < 16`, and the rejected law would put `10` on the trivial list. -/
theorem rejected_law : ¬ arena.Law MirrorConjugateDisc.Ray.rejected := by
  intro h
  let σ : ℚ⟮(-2 : ℝ)⟯ →+* ℂ := Complex.ofRealHom.comp (algebraMap ℚ⟮(-2 : ℝ)⟯ ℝ)
  have hg : σ (AdjoinSimple.gen ℚ (-2 : ℝ)) = ((-2 : ℝ) : ℂ) := by
    simp only [σ, RingHom.comp_apply, AdjoinSimple.algebraMap_gen, Complex.ofRealHom_eq_coe]
  have hn : ‖((-2 : ℝ) : ℂ)‖ = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
  refine rhs_ten ((h (lam := -2) σ ?_ ?_ 10).1
    ⟨0, Or.inl (by simp [MirrorConjugateDisc.Ray.rejected, realize])⟩)
  · rw [hg, Complex.ofReal_re]; norm_num
  · rw [hg, hn]; norm_num

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_left) where
  actual := MirrorConjugateDisc.Ray.actual
  bridge := by simp only [MirrorConjugateDisc.Ray.actual, realize]
  variation := ⟨by simpa only [arena, MirrorConjugateDisc.Ray.actual, realize] using
      @mirrorStep_hits_iff_of_left,
    MirrorConjugateDisc.Ray.rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorConjugateDisc.Ray.actual MirrorConjugateDisc.Ray.rejected rejected_law
  dependence := MirrorConjugateDisc.Ray.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_left) (Realization MirrorConjugateDisc.Ray.family) Unit Unit
    where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.mirrorStep_hits_iff_of_left.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.Left.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MirrorConjugateDisc.Ray.family MirrorConjugateDisc.Ray.actual.readout
    MirrorConjugateDisc.Ray.actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Left

/-! ### `exists_emb`: the root -/

namespace Emb

/-- Parameters: the number `lam` and the field `F` of universe `u` with its field structure and
its `ℚ`-algebra structure. State: the root. Observation: the root itself. -/
abbrev Params := Σ _ : ℝ, Σ F : Type u, Σ inst : Field F, letI := inst; Algebra ℚ F

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} (fun p => p.2.1) (fun p => p.2.1)

/-- The root. -/
def actual : Realization family.{u} :=
  realize family (fun _ _ y => y) (fun e => nomatch e)

open Classical in
/-- A root of the minimal polynomial over `ℤ` in `F` when there is one, else the given point;
this reading drops the hypothesis that the given point is a root whenever a root exists. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p y => letI := p.2.2.1; letI := p.2.2.2;
    if h : ∃ z : p.2.1, aeval z (minpoly ℤ p.1) = 0 then h.choose else y) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam → ∀ {F : Type u} [instF : Field F] [instA : Algebra ℚ F]
    (y : F), aeval (R.readout () ⟨lam, F, instF, instA⟩ y) (minpoly ℤ lam) = 0 →
    ∃ σ : ℚ⟮lam⟯ →+* F, σ (AdjoinSimple.gen ℚ lam) = y

/-- `0` generates `ℚ⟮0⟯` as the element `0`. -/
private theorem gen_zero : AdjoinSimple.gen ℚ (0 : ℝ) = 0 :=
  Subtype.ext (AdjoinSimple.coe_gen ℚ (0 : ℝ))

/-- With the reading that drops the root condition, `lam = 0`, `F = ULift ℚ` and `y = 1`: the
minimal polynomial `X` has the root `0`, so the condition holds, but every embedding sends `0`
to `0`, not to `1`. -/
theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hc : (minpoly ℤ (0 : ℝ)).coeff 0 = 0 := by
    have h0 := minpoly.aeval ℤ (0 : ℝ)
    rw [← coeff_zero_eq_aeval_zero'] at h0
    simpa using h0
  have hex : ∃ z : ULift.{u} ℚ, aeval z (minpoly ℤ (0 : ℝ)) = 0 :=
    ⟨0, by rw [← coeff_zero_eq_aeval_zero', hc, map_zero]⟩
  obtain ⟨σ, hσ⟩ := h (lam := 0) isIntegral_zero (F := ULift.{u} ℚ) 1 (by
    simp only [rejected, realize]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec)
  rw [gen_zero, map_zero] at hσ
  exact zero_ne_one hσ

private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨0, ULift.{u} ℚ, inferInstance, inferInstance⟩, 0, 1, fun h => ?_⟩
  change (0 : ULift.{u} ℚ) = 1 at h
  exact zero_ne_one h

def source : Registration arena.{u} (type_of% @exists_emb.{u}) where
  actual := actual.{u}
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @exists_emb.{u},
    rejected.{u}, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_emb.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.exists_emb.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers.Emb.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg", "fn",
        "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Emb

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers

end
