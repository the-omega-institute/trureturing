import D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary

open _root_.D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature :=
  SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ t => 1 - ((mixedState t)^2).trace) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (t : ℚ), r.readout () () t = 1/2 - t^2

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro claim
  have h := claim 0
  change (0 : ℚ) = 1/2 - 0^2 at h
  norm_num at h

private theorem entropy_depends_on_parameter :
    1 - ((mixedState 0)^2).trace ≠ 1 - ((mixedState 1)^2).trace := by
  rw [mixed_state_linear_entropy, mixed_state_linear_entropy]
  norm_num

def entropySource : Registration arena (type_of% (@mixed_state_linear_entropy)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨mixed_state_linear_entropy, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 0, 1, entropy_depends_on_parameter⟩

def entropyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mixed_state_linear_entropy) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary.mixed_state_linear_entropy.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary.entropySource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨entropySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => 1 - ((mixedState t)^2).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary
