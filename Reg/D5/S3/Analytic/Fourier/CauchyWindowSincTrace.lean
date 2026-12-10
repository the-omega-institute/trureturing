import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyWindowSincTrace
import Reg.Support.SingleDependentReadout

/-! The positive-ray integral observation in the shifted sinc-square bound. -/

namespace Reg.D5.S3.Analytic.Fourier.CauchyWindowSincTrace

open _root_.D5.S3.Analytic.Fourier.CauchyWindowSincTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit MeasureTheory Set

noncomputable section

abbrev integralSignature := signature Unit (fun _ => ℝ → ℝ) (fun _ => ℝ)

private def actual : Realization integralSignature :=
  realize integralSignature (fun _ _ f => ∫ s in Ioi (0 : ℝ), f s) (fun e => nomatch e)

private def rejected : Realization integralSignature :=
  realize integralSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := integralSignature
  Law V := ∀ {r R : ℝ}, 0 < r → 0 < R →
    r * Real.exp (-r * R) * (Real.pi - 2 / R) ≤
      V.readout () () (fun s => r * Real.exp (-r * s) * Real.sinc (s - R) ^ 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (r := 1) (R := 1) zero_lt_one zero_lt_one
  change 1 * Real.exp (-1 * 1) * (Real.pi - 2 / 1) ≤ 0 at hbad
  have hpi : 0 < Real.pi - 2 / 1 := by linarith [Real.pi_gt_three]
  exact (not_le_of_gt (mul_pos (mul_pos zero_lt_one (Real.exp_pos _)) hpi)) hbad

private theorem dependence : ObservationalDependence integralSignature actual := by
  intro _
  refine ⟨(), fun _ => 0, fun s => Real.exp (-s), ?_⟩
  change (∫ _ : ℝ in Ioi (0 : ℝ), (0 : ℝ)) ≠ ∫ s in Ioi (0 : ℝ), Real.exp (-s)
  have h : (∫ s in Ioi (0 : ℝ), Real.exp (-s)) = 1 := by
    simpa only [neg_mul, one_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, div_one]
      using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (0 : ℝ)
  rw [integral_zero, h]
  exact zero_ne_one

def family : Registration arena (type_of% @shifted_sinc_sq_energy_ge) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shifted_sinc_sq_energy_ge, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shifted_sinc_sq_energy_ge) (Realization integralSignature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyWindowSincTrace.shifted_sinc_sq_energy_ge.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyWindowSincTrace.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integralSignature (fun _ _ f => ∫ s in Ioi (0 : ℝ), f s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyWindowSincTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.CauchyWindowSincTrace
