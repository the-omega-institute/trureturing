import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CauchyCellLocalizedTrace
import Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe
import Reg.Support.SingleDependentReadout

/-! The signed phase field is observed through all unit-cell localizations. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell
open _root_.Reg.Support LeanInformationAudit MeasureTheory Set

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellLocalizedTrace

set_option autoImplicit false

noncomputable section

open _root_.Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe
  (phaseSignature phaseActual phaseZero phase_one_ne_two phase_dependence)

abbrev localizationArena : Arena where
  signature := phaseSignature
  Law R := ∀ {b : ℝ}, 0 < b → ∀ (φ : ℝ) {s : Set ℝ} (hs : MeasurableSet s),
    TraceClass.tracePairing (localizeCell s hs) (R.readout () b φ) =
      ((aliasMass (2 * Real.pi) b φ : ℂ) - 1) * (Measure.real (cellMeasure 1) s : ℂ)

private theorem zero_rejected : ¬ localizationArena.Law phaseZero := by
  intro h
  have hunit : Measure.real (cellMeasure 1) univ = 1 := by simp [cellMeasure, Measure.real]
  have hall (φ : ℝ) : aliasMass (2 * Real.pi) 1 φ = 1 := by
    have hφ := h (b := 1) zero_lt_one φ MeasurableSet.univ
    change TraceClass.tracePairing (localizeCell univ MeasurableSet.univ) 0 =
      ((aliasMass (2 * Real.pi) 1 φ : ℂ) - 1) * (Measure.real (cellMeasure 1) univ : ℂ) at hφ
    rw [map_zero, hunit, Complex.ofReal_one, mul_one] at hφ
    exact Complex.ofReal_injective (sub_eq_zero.mp hφ.symm)
  exact phase_one_ne_two ((hall 1).trans (hall 2).symm)

def localizationFamily :
    Registration localizationArena (type_of% @localized_trace_equalCellOscillation) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@localized_trace_equalCellOscillation, phaseZero, zero_rejected⟩
  sensitivity := SingleDependentReadout.sensitivity
    localizationArena.Law phaseActual phaseZero zero_rejected
  dependence := phase_dependence

def localizationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@localized_trace_equalCellOscillation) (Realization phaseSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.localized_trace_equalCellOscillation.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellLocalizedTrace.localizationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨localizationArena⟩
  objectArena := .source ⟨localizationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source localizationArena ⟨localizationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ b φ => equalCellOscillation b φ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellLocalizedTrace
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellLocalizedTrace
