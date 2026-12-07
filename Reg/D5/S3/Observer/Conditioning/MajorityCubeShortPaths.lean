import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.MajorityCubeShortPaths
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.MajorityCubeShortPaths
open _root_.D5.S3.Observer.Conditioning.MajorityCubeShortPaths
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev portSignature := SingleDependentReadout.signature Unit (fun _ => Observation) (fun _ => ℕ)
def measured : Realization portSignature :=
  realize portSignature (fun _ _ p => observed p) (fun e => nomatch e)
def erased : Realization portSignature :=
  realize portSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def full : Observation := ⟨allPorts,fun _ => 0⟩

private theorem depends : ObservationalDependence portSignature measured := by
  intro _
  refine ⟨(),(⟨{0},fun _ => 0⟩ : Observation),(⟨∅,fun _ => 0⟩ : Observation),?_⟩
  change observed ⟨{0},fun _ => 0⟩ ≠ observed ⟨∅,fun _ => 0⟩
  decide +kernel

abbrev portArena : Arena where
  signature := portSignature
  Law observer := ∀ (p : Observation), 32 < p.retained.card → compatible 3 p →
    observer.readout () () p = 1 ∧
      ∃ q : Observation, q.retained.card=43 ∧ compatible 2 q ∧ observed q=2

private theorem erased_fails : ¬portArena.Law erased := by
  intro law
  have bad := (law full (by decide +kernel) (fun _ _ _ _ _ => rfl)).1
  change (0 : ℕ)=1 at bad
  omega

def registrationEvidence : Registration portArena (type_of% (@majority_label_count)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@majority_label_count, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity portArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@majority_label_count) (Realization portSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.MajorityCubeShortPaths.majority_label_count.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.MajorityCubeShortPaths.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨portArena⟩
  objectArena := .source ⟨portArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source portArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize portSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of distinct readings on the retained addresses.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.MajorityCubeShortPaths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.MajorityCubeShortPaths
