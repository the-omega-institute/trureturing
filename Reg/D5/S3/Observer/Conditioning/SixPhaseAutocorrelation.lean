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

abbrev phaseSignature := SingleDependentReadout.signature Unit (fun _ => Fin 6 → ℝ) (fun _ => ℝ)

def measured : Realization phaseSignature :=
  realize phaseSignature (fun _ _ a => variation a) (fun e => nomatch e)

def erased : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def pointMass : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

private theorem depends : ObservationalDependence phaseSignature measured := by
  intro _
  refine ⟨(), fun _ => 0, pointMass, ?_⟩
  change variation (fun _ => 0) ≠ variation pointMass
  norm_num [half_turn_variation, bias, energy, pointMass]

abbrev phaseArena : Arena where
  signature := phaseSignature
  Law observer := ∀ a : Fin 6 → ℝ,
    observer.readout () () a = max (bias a ^ 2) (2 * energy a - bias a ^ 2)

private theorem erased_fails : ¬ phaseArena.Law erased := by
  intro h
  have wrong := h pointMass
  change 0 = max (bias pointMass ^ 2) (2 * energy pointMass - bias pointMass ^ 2) at wrong
  norm_num [pointMass, bias, energy] at wrong

def registrationEvidence : Registration phaseArena (type_of% (@half_turn_variation)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@half_turn_variation, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity phaseArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@half_turn_variation) (Realization phaseSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SixPhaseAutocorrelation.half_turn_variation.audit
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
  readout := some (realize phaseSignature (fun _ _ a => variation a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the actual half-turn variation at the supplied input law.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SixPhaseAutocorrelation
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

end Reg.D5.S3.Observer.Conditioning.SixPhaseAutocorrelation
