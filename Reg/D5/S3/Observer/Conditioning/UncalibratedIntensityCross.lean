import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.UncalibratedIntensityCross
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.UncalibratedIntensityCross
open _root_.D5.S3.Observer.Conditioning.UncalibratedIntensityCross
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev fitSignature := SingleDependentReadout.signature Unit (fun _ => Catalogue) (fun _ => Set (Finset ℕ))
def measured : Realization fitSignature :=
  realize fitSignature (fun _ _ p => possible p) (fun e => nomatch e)
def erased : Realization fitSignature :=
  realize fitSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def identical : Catalogue := ⟨fun _ => 0,fun _ => 0⟩

private theorem all_identical (m : Finset ℕ) : m∈possible identical :=
  ⟨0,0,fun _ _ => rfl⟩

private theorem depends : ObservationalDependence fitSignature measured := by
  intro _
  refine ⟨(),square,identical,?_⟩
  change possible square ≠ possible identical
  intro eq
  have yes := all_identical corners
  rw [← eq] at yes
  exact ((four_address_intensity_criterion square).2 rfl).1 yes

abbrev fitArena : Arena where
  signature := fitSignature
  Law observer := ∀ c : Catalogue, criterion c (observer.readout () () c)

private theorem erased_fails : ¬fitArena.Law erased := by
  intro law
  have member := ((law square).2 rfl).2 0 (by decide)
  exact member

def registrationEvidence : Registration fitArena (type_of% (@four_address_intensity_criterion)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@four_address_intensity_criterion, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity fitArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_address_intensity_criterion) (Realization fitSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.UncalibratedIntensityCross.four_address_intensity_criterion.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.UncalibratedIntensityCross.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨fitArena⟩
  objectArena := .source ⟨fitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fitArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fitSignature (fun _ _ p => possible p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for an actual common-offset intensity fit on a selected address set.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.UncalibratedIntensityCross
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.UncalibratedIntensityCross
