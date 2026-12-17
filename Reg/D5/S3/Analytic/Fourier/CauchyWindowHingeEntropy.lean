import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy
import Reg.Support.SingleDependentReadout

/-! The threshold-dependent weighted hinge integral as a scalar observation. -/

namespace Reg.D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy

open _root_.D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit MeasureTheory Set

noncomputable section

private def chord (t s : ℝ) : ℝ :=
  (max (s - t) 0 - s * (1 - t)) / (s * (1 - s))

abbrev integralSignature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization integralSignature :=
  realize integralSignature (fun _ _ t => ∫ s in Ioo (0 : ℝ) 1, chord t s) (fun e => nomatch e)

private def rejected : Realization integralSignature :=
  realize integralSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := integralSignature
  Law V := ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
    IntegrableOn (chord t) (Ioo 0 1) volume ∧ V.readout () () t = -Real.binEntropy t

private theorem half_pos : (0 : ℝ) ≤ 2⁻¹ := by norm_num

private theorem half_le : (2 : ℝ)⁻¹ ≤ 1 := by norm_num

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 2⁻¹ half_pos half_le).2
  change 0 = -Real.binEntropy (2⁻¹) at hbad
  rw [Real.binEntropy_two_inv] at hbad
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private theorem dependence : ObservationalDependence integralSignature actual := by
  intro _
  refine ⟨(), 0, 2⁻¹, ?_⟩
  change (∫ s in Ioo (0 : ℝ) 1, chord 0 s) ≠ ∫ s in Ioo (0 : ℝ) 1, chord (2⁻¹) s
  simp only [chord]
  rw [(hinge_chord_integral 0 le_rfl zero_le_one).2,
    (hinge_chord_integral (2⁻¹) half_pos half_le).2, Real.binEntropy_zero, Real.binEntropy_two_inv]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

def family : Registration arena (type_of% @hinge_chord_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hinge_chord_integral, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hinge_chord_integral) (Realization integralSignature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy.hinge_chord_integral.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integralSignature
    (fun _ _ t => ∫ s in Ioo (0 : ℝ) 1, chord t s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy
