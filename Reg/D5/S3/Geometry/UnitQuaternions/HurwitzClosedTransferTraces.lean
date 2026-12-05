import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces

namespace Reg.D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces

open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev traceSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ × ℚ × ℚ × ℚ)

private def actualTrace : Realization traceSignature :=
  realize traceSignature (fun _ _ => closedTrace) (fun e => nomatch e)

private def erasedTrace : Realization traceSignature :=
  realize traceSignature (fun _ _ _ => (0, 0, 0, 0)) (fun e => nomatch e)

private abbrev traceArena : Arena := ⟨traceSignature, fun R => ClosedTraceLaw (R.readout () ())⟩

private theorem erasedTrace_fails : ¬ traceArena.Law erasedTrace := by
  intro h
  have h' := (h 1 (by decide)).1
  change (0 : ℚ) = 16 ^ 1 + 2 * 4 ^ 1 at h'
  norm_num at h'

private theorem trace_dependence : ObservationalDependence traceSignature actualTrace := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  intro h
  have h₁ := (closed_transfer_traces 1 (by decide)).1
  have h₂ := (closed_transfer_traces 2 (by decide)).1
  have equality : (closedTrace 1).1 = (closedTrace 2).1 := congrArg Prod.fst h
  rw [h₁, h₂] at equality
  norm_num at equality

def traceFamily : Registration traceArena (type_of% @closed_transfer_traces) where
  actual := actualTrace
  bridge := Iff.rfl
  variation := ⟨closed_transfer_traces, erasedTrace, erasedTrace_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity traceArena.Law actualTrace erasedTrace erasedTrace_fails
  dependence := trace_dependence

def traceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@closed_transfer_traces) (Realization traceSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces.closed_transfer_traces.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces.traceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨traceArena⟩
  objectArena := .source ⟨traceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceArena ⟨traceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSignature (fun _ _ => closedTrace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev spectrumSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Bool) (fun _ => ℕ × ℕ × ℕ)

private def actualSpectrum : Realization spectrumSignature :=
  realize spectrumSignature (fun _ _ => scaledEigenvalueMultiplicity) (fun e => nomatch e)

private def erasedSpectrum : Realization spectrumSignature :=
  realize spectrumSignature (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)

private abbrev spectrumArena : Arena :=
  ⟨spectrumSignature, fun R => MultiplicityLaw (R.readout () ())⟩

private theorem erasedSpectrum_fails : ¬ spectrumArena.Law erasedSpectrum := by
  intro h
  have h' : (0 : ℕ) = 9 := congrArg Prod.fst h.1
  omega

private theorem spectrum_dependence : ObservationalDependence spectrumSignature actualSpectrum := by
  intro _
  refine ⟨(), false, true, ?_⟩
  intro h
  have equality : scaledEigenvalueMultiplicity false = scaledEigenvalueMultiplicity true := h
  rw [scaled_transfer_multiplicities.1, scaled_transfer_multiplicities.2] at equality
  have h' : (9 : ℕ) = 18 := congrArg Prod.fst equality
  omega

def spectrumFamily : Registration spectrumArena (type_of% @scaled_transfer_multiplicities) where
  actual := actualSpectrum
  bridge := Iff.rfl
  variation := ⟨scaled_transfer_multiplicities, erasedSpectrum, erasedSpectrum_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity spectrumArena.Law
    actualSpectrum erasedSpectrum erasedSpectrum_fails
  dependence := spectrum_dependence

def spectrumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaled_transfer_multiplicities) (Realization spectrumSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces.scaled_transfer_multiplicities.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces.spectrumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spectrumArena⟩
  objectArena := .source ⟨spectrumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spectrumArena ⟨spectrumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spectrumSignature (fun _ _ => scaledEigenvalueMultiplicity) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces
