import D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Zero lattice mass fails the inverse-square comparison even with all four
rates equal to one. -/

set_option autoImplicit false

open LeanInformationAudit MeasureTheory
open scoped ENNReal

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection
  (fourthGap_bounded_lattice_signed_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap (tetrahedron_volume_real)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (rate)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev gridSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : Fin 3 → ℝ, ℕ)
    (fun _ => ℝ) (fun _ => ℝ)

private def actualGrid : Realization gridSignature :=
  realize gridSignature
    (fun _ p r => positiveRemainder [r, rate (p.1 0) p.2, rate (p.1 1) p.2,
      rate (p.1 2) p.2] p.2 0)
    (fun e => nomatch e)

private def zeroGrid : Realization gridSignature :=
  realize gridSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def gridArena : Arena where
  signature := gridSignature
  Law R := ∀ (a : Fin 3 → ℝ) (cutoff : ℝ), 0 ≤ cutoff →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam : ℝ), 0 < k →
      0 ≤ lam → lam ≤ cutoff → lam ≤ k →
      let r := 1 - lam / (k : ℝ)
      let linear := fun x : Fin 3 → ℝ => (∑ i, x i * a i) - lam * (1 - ∑ i, x i)
      let quadratic := fun x : Fin 3 → ℝ => ((∑ i, x i * (a i)^2) - (linear x)^2) / 2
      |R.readout () ⟨a, k⟩ r / (k : ℝ)^3 -
        ((∫ x in simplexCoords 4, Real.exp (linear x)) +
         (∫ x in simplexCoords 4, Real.exp (linear x) * (6 + quadratic x)) / (k : ℝ))| ≤
        C / (k : ℝ)^2

private theorem zero_grid_rejected : ¬ gridArena.Law zeroGrid := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 0 0 le_rfl
  obtain ⟨k, hk⟩ := exists_nat_gt (6 * C + 1)
  have hkreal : 0 < (k : ℝ) := by linarith
  have hkpos : 0 < k := by exact_mod_cast hkreal
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hunit : (∫ _ : Fin 3 → ℝ in simplexCoords 4, (1 : ℝ)) = 1 / 6 := by
    rw [setIntegral_const, measureReal_def, tetrahedron_volume_real]
    norm_num
  have hsix : (∫ _ : Fin 3 → ℝ in simplexCoords 4, (6 : ℝ)) = 1 := by
    rw [setIntegral_const, measureReal_def, tetrahedron_volume_real]
    norm_num
  have htest := hbound k 0 hkpos le_rfl le_rfl hkreal.le
  norm_num [zeroGrid, realize, hunit, hsix] at htest
  rw [show -(k : ℝ)⁻¹ + -(1 / 6 : ℝ) = -(1 / 6 + (k : ℝ)⁻¹) by ring,
    abs_neg, abs_of_nonneg (by positivity)] at htest
  have hlim : (1 : ℝ) / 6 ≤ C / (k : ℝ)^2 :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans htest
  have hlarge := (le_div_iff₀ (sq_pos_of_pos hkreal)).1 hlim
  have hsquare : (k : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  linarith

def gridFamily : Registration gridArena (type_of% @fourthGap_bounded_lattice_signed_correction) where
  actual := actualGrid
  bridge := Iff.rfl
  variation := ⟨@fourthGap_bounded_lattice_signed_correction, zeroGrid, zero_grid_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity gridArena.Law
    actualGrid zeroGrid zero_grid_rejected
  dependence := _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap.actual_grid_dependence

def gridAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourthGap_bounded_lattice_signed_correction) (Realization gridSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection.gridAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection.gridFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gridArena⟩
  objectArena := .source ⟨gridArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gridArena ⟨gridFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gridSignature actualGrid.readout actualGrid.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection
