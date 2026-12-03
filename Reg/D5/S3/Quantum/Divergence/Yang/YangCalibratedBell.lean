import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Divergence.Yang.YangCalibratedBell
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Divergence.Yang.YangCalibratedBell

open YangCalibratedScalar
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ t => actualQ t) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := TraceRegularity actualC (R.readout () ()) bellD

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h.Q_zero
  change (0 : ℝ) = 1 at hz
  norm_num at hz

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change actualQ 0 ≠ actualQ 1
  intro he
  have hs := actual_trace_regularity.Q_support 1 ⟨by norm_num, le_rfl⟩
  rw [← he, actualQ_zero] at hs
  linarith [actual_trace_regularity.D_pos]

def source_registration : Registration arena (type_of% @actual_trace_regularity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_trace_regularity, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_trace_regularity) (Realization signature) Unit Unit := {
  unitName := `YangCalibratedScalar.actual_trace_regularity.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.Yang.YangCalibratedBell.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => actualQ t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.Yang.YangCalibratedBell
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.Divergence.Yang.YangCalibratedBell
