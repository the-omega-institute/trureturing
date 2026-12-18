import D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common

/-! Source-realized audit of the real-count module. The registration reads the real conjugate
`σ lam` in the hypothesis that every real conjugate is below `1`. It is witnessed by `lam = 1`,
an algebraic integer of degree `1` with one real embedding, so that the count hypothesis reads
`1 ≤ 16 ^ r₁`, whose conjugate `1` is not below `1`, and the start `28/13`, which reaches `2` in
seven steps. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
  (isIntegral_lamS conj_mem_aroots rhs_start)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Polynomial
open scoped Real

/-! ### `mirrorStep_hits_iff_of_real_count`: the real conjugate -/

namespace Count

/-- The constant `0`, which drops the hypothesis on the real conjugates. -/
private def rejected : Realization MirrorLineAddress.Face.family :=
  realize MirrorLineAddress.Face.family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := MirrorLineAddress.Face.family
  Law R := ∀ {lam : ℝ}, IsIntegral ℤ lam →
    (3011 / 96 + 581 * √249 / 288 : ℝ) ^
        ((minpoly ℚ lam).natDegree - Nat.card (ℚ⟮lam⟯ →+* ℝ)) ≤ 16 ^ Nat.card (ℚ⟮lam⟯ →+* ℝ) →
    (∀ σ : ℚ⟮lam⟯ →+* ℝ, R.readout () lam σ < 1) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- `lam = 1` has degree `1` and at least one real embedding, so the exponent `1 - r₁` is `0` and
the count hypothesis is `1 ≤ 16 ^ r₁`. -/
private theorem count_one :
    (3011 / 96 + 581 * √249 / 288 : ℝ) ^
        ((minpoly ℚ (1 : ℝ)).natDegree - Nat.card (ℚ⟮(1 : ℝ)⟯ →+* ℝ)) ≤
      16 ^ Nat.card (ℚ⟮(1 : ℝ)⟯ →+* ℝ) := by
  have : FiniteDimensional ℚ ℚ⟮(1 : ℝ)⟯ :=
    IntermediateField.adjoin.finiteDimensional isIntegral_one
  have : NumberField ℚ⟮(1 : ℝ)⟯ := ⟨⟩
  have : Nonempty (ℚ⟮(1 : ℝ)⟯ →+* ℝ) := ⟨(ℚ⟮(1 : ℝ)⟯).val.toRingHom⟩
  have hpos : 0 < Nat.card (ℚ⟮(1 : ℝ)⟯ →+* ℝ) := Nat.card_pos
  rw [minpoly.one, ← C_1, natDegree_X_sub_C, Nat.sub_eq_zero_of_le hpos, pow_zero]
  exact one_le_pow₀ (by norm_num)

/-- Under `mirrorStep 1` the start `28/13` runs through `2/13, 12, 10, 8, 6, 4` to `2`. -/
private theorem orbit_one : (mirrorStep 1)^[7] ((28/13 : ℚ) : ℝ) = 2 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  norm_num [mirrorStep]

/-- With the constant `0`, the multiplier `1`, an algebraic integer of degree `1` with one real
embedding, passes every hypothesis, and `28/13` reaches `2` in seven steps while it is not on
the trivial list. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact rhs_start ((h (lam := 1) isIntegral_one count_one
    (fun _ => by simp [rejected, realize]) (28/13)).1 ⟨7, Or.inr orbit_one⟩)

/-- The inclusion of `ℚ⟮2 - √2⟯` in `ℝ` sends `2 - √2` to itself, and the embedding given by the
real root `2 + √2` of its minimal polynomial sends it to `2 + √2`. -/
private theorem dependence : ObservationalDependence MirrorLineAddress.Face.family
    MirrorLineAddress.Face.actual := by
  intro _
  have hroot : (2 + √2 : ℝ) ∈ (minpoly ℚ (2 - √2 : ℝ)).aroots ℝ := by
    have hC := conj_mem_aroots
    rw [mem_aroots] at hC ⊢
    refine ⟨hC.1, ?_⟩
    have h2 := aeval_algebraMap_apply ℂ (2 + √2 : ℝ) (minpoly ℚ (2 - √2 : ℝ))
    rw [Complex.coe_algebraMap] at h2
    rw [h2] at hC
    exact_mod_cast hC.2
  refine ⟨2 - √2, (ℚ⟮(2 - √2 : ℝ)⟯).val.toRingHom,
    ((algHomAdjoinIntegralEquiv ℚ (K := ℝ) isIntegral_lamS).symm ⟨_, hroot⟩).toRingHom,
    fun he => ?_⟩
  change (ℚ⟮(2 - √2 : ℝ)⟯).val.toRingHom (AdjoinSimple.gen ℚ (2 - √2 : ℝ)) =
    ((algHomAdjoinIntegralEquiv ℚ (K := ℝ) isIntegral_lamS).symm ⟨_, hroot⟩).toRingHom
      (AdjoinSimple.gen ℚ (2 - √2 : ℝ)) at he
  have h1 : (ℚ⟮(2 - √2 : ℝ)⟯).val.toRingHom (AdjoinSimple.gen ℚ (2 - √2 : ℝ)) = 2 - √2 :=
    AdjoinSimple.coe_gen ℚ (2 - √2 : ℝ)
  have h2 : ((algHomAdjoinIntegralEquiv ℚ (K := ℝ) isIntegral_lamS).symm ⟨_, hroot⟩).toRingHom
      (AdjoinSimple.gen ℚ (2 - √2 : ℝ)) = 2 + √2 :=
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ isIntegral_lamS _
  rw [h1, h2] at he
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  linarith

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_real_count) where
  actual := MirrorLineAddress.Face.actual
  bridge := by simp only [MirrorLineAddress.Face.actual, realize]
  variation := ⟨by simpa only [arena, MirrorLineAddress.Face.actual, realize] using
      @mirrorStep_hits_iff_of_real_count,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorLineAddress.Face.actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_real_count) (Realization MirrorLineAddress.Face.family)
    Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces.mirrorStep_hits_iff_of_real_count.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces.Count.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces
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

end Count

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces

end
