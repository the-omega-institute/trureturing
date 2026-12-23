import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A weighted cutoff shift preserves the previous inverse-linear comparison and
violates the signed comparison at four unit rates. -/

set_option autoImplicit false

open LeanInformationAudit MeasureTheory
open scoped ENNReal

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection
  (fourthGap_uniform_lattice_signed_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap (tetrahedron_volume_real uniformNormalization uniformPower)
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

private def shiftedGrid : Realization gridSignature :=
  realize gridSignature
    (fun role p r => actualGrid.readout role p r -
      (p.2 : ℝ)^2 / (1 + (p.2 : ℝ) * (1 - r)))
    (fun e => nomatch e)

private def gridArena : Arena where
  signature := gridSignature
  Law R := ∀ (a : Fin 3 → ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam : ℝ), 0 < k →
      0 ≤ lam → lam ≤ k →
      let r := 1 - lam / (k : ℝ)
      let linear := fun x : Fin 3 → ℝ => (∑ i, x i * a i) - lam * (1 - ∑ i, x i)
      let quadratic := fun x : Fin 3 → ℝ => ((∑ i, x i * (a i)^2) - (linear x)^2) / 2
      (1 + lam) * |R.readout () ⟨a, k⟩ r / (k : ℝ)^3 -
        ((∫ x in simplexCoords 4, Real.exp (linear x)) +
         (∫ x in simplexCoords 4, Real.exp (linear x) * (6 + quadratic x)) / (k : ℝ))| ≤
        C / (k : ℝ)^2 ∧
        (1 + lam) * (∫ x in simplexCoords 4,
          |uniformNormalization k * uniformPower a k r x -
            Real.exp (linear x) * (1 + (6 + quadratic x) / (k : ℝ))|) ≤ C / (k : ℝ)^2

private theorem shifted_grid_rejected : ¬ gridArena.Law shiftedGrid := by
  intro hShift
  obtain ⟨C, hC, hactual⟩ := fourthGap_uniform_lattice_signed_correction 0
  obtain ⟨D, hD, hshift⟩ := hShift 0
  obtain ⟨k, hk⟩ := exists_nat_gt (C + D + 1)
  have hkreal : 0 < (k : ℝ) := by linarith
  have hkpos : 0 < k := by exact_mod_cast hkreal
  have h₀ := (hactual k 0 hkpos le_rfl hkreal.le).1
  have h₁ := (hshift k 0 hkpos le_rfl hkreal.le).1
  have hunit : (∫ _ : Fin 3 → ℝ in simplexCoords 4, (1 : ℝ)) = 1 / 6 := by
    rw [setIntegral_const, measureReal_def, tetrahedron_volume_real]
    norm_num
  have hsix : (∫ _ : Fin 3 → ℝ in simplexCoords 4, (6 : ℝ)) = 1 := by
    rw [setIntegral_const, measureReal_def, tetrahedron_volume_real]
    norm_num
  norm_num [actualGrid, shiftedGrid, realize, rate, hunit, hsix] at h₀ h₁
  let A := positiveRemainder [1, 1, 1, 1] k 0
  let B := 1 / 6 + (k : ℝ)⁻¹
  change |A / (k : ℝ)^3 - B| ≤ C / (k : ℝ)^2 at h₀
  change |(A - (k : ℝ)^2) / (k : ℝ)^3 - B| ≤ D / (k : ℝ)^2 at h₁
  have hEq : (A / (k : ℝ)^3 - B) - ((A - (k : ℝ)^2) / (k : ℝ)^3 - B) = 1 / (k : ℝ) := by
    field_simp
    ring
  have hErr : (1 : ℝ) / k ≤ (C + D) / (k : ℝ)^2 := by
    rw [add_div, ← abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / k), ← hEq]
    exact (abs_sub _ _).trans (add_le_add h₀ h₁)
  have hFinal := (le_div_iff₀ (sq_pos_of_pos hkreal)).1 hErr
  have hMul : (1 : ℝ) / k * (k : ℝ)^2 = (k : ℝ) := by field_simp
  rw [hMul] at hFinal
  linarith

def gridFamily : Registration gridArena (type_of% @fourthGap_uniform_lattice_signed_correction) where
  actual := actualGrid
  bridge := Iff.rfl
  variation := ⟨@fourthGap_uniform_lattice_signed_correction, shiftedGrid, shifted_grid_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity gridArena.Law
    actualGrid shiftedGrid shifted_grid_rejected
  dependence := _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap.actual_grid_dependence

def gridAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourthGap_uniform_lattice_signed_correction) (Realization gridSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection.gridAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection.gridFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "arg", "fn",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection
