import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SixPhaseAutocorrelation
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SixPhaseAutocorrelation
open _root_.D5.S3.Observer.Conditioning.SixPhaseAutocorrelation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev phaseSignature := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization phaseSignature :=
  realize phaseSignature (fun _ _ p => parityFloor p) (fun e => nomatch e)

def erased : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence phaseSignature measured := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change parityFloor 0 ≠ parityFloor 1
  norm_num [parityFloor]

abbrev phaseArena : Arena where
  signature := phaseSignature
  Law observer := ∀ p v : ℝ, (∃ a, Probability a ∧ bias a=p ∧ variation a=v) ↔
    |p| ≤ 1 ∧ observer.readout () () p ≤ v ∧ v ≤ 1

private theorem erased_fails : ¬ phaseArena.Law erased := by
  intro law
  have witness := (law 1 0).2 (by norm_num [erased, realize])
  have impossible := (fixed_parity_range 1 0).1 witness
  norm_num [parityFloor] at impossible

def registrationEvidence : Registration phaseArena (type_of% (@fixed_parity_range)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@fixed_parity_range, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity phaseArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_parity_range) (Realization phaseSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SixPhaseAutocorrelation.fixed_parity_range.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SixPhaseAutocorrelation.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ _ p => parityFloor p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the least possible variation at the supplied parity bias.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SixPhaseAutocorrelation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg","arg","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.SixPhaseAutocorrelation
