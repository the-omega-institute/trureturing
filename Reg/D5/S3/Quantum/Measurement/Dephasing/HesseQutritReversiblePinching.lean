import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Dephasing.HesseQutritReversiblePinching
import Reg.Support.SingleDependentReadout

/-! Readout binding for the reduced system channel of the joint qutrit construction. -/

open _root_.D5.S3.Quantum.Measurement.Dephasing.HesseQutritReversiblePinching
open _root_.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination (dephase)
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceLeft)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Matrix

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.HesseQutritReversiblePinching

private abbrev System := Matrix (Fin 8) (Fin 8) ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => System) (fun _ => System)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (η : ℝ), 0 ≤ η → η ≤ 1 →
    star (pinchPhase η) * pinchPhase η = 1 ∧
      (controlled (pinchPhase η))ᴴ * controlled (pinchPhase η) = 1 ∧
      (∀ ρ : System, R.readout () η ρ = dephase η ρ) ∧
      ∀ ρ : System, partialTraceLeft ((controlled (pinchPhase η))ᴴ *
        encoded (pinchPhase η) ρ * controlled (pinchPhase η)) = ρ

private def actual : Realization signature :=
  realize signature (fun _ η ρ => partialTraceLeft (encoded (pinchPhase η) ρ))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero : (0 : ℝ) ≤ 1 := by norm_num
  have hread := (h 0 le_rfl hzero).2.2.1 (1 : System)
  change (0 : System) = dephase 0 1 at hread
  simp [dephase] at hread

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 1, 0, ?_⟩
  change partialTraceLeft (encoded (pinchPhase 0) (1 : System)) ≠
    partialTraceLeft (encoded (pinchPhase 0) (0 : System))
  have hzero : (0 : ℝ) ≤ 1 := by norm_num
  have hread := (qutrit_reversible_partial_pinching 0 le_rfl hzero).2.2.1
  rw [hread, hread]
  simp [dephase]

def family : Registration arena (type_of% @qutrit_reversible_partial_pinching) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨qutrit_reversible_partial_pinching, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@qutrit_reversible_partial_pinching) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.Measurement.Dephasing.HesseQutritReversiblePinching
      "qutrit_reversible_partial_pinching") "audit"
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.HesseQutritReversiblePinching.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η ρ => partialTraceLeft (encoded (pinchPhase η) ρ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.HesseQutritReversiblePinching
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.HesseQutritReversiblePinching
