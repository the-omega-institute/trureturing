import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.FiveRotorThroatClock
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.FiveRotorThroatClock
open _root_.D5.S3.Observer.Conditioning.FiveRotorThroatClock
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev rotorSignature := SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ)
def measured : Realization rotorSignature :=
  realize rotorSignature (fun _ _ n => throat n) (fun e => nomatch e)
def erased : Realization rotorSignature :=
  realize rotorSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence rotorSignature measured := by
  intro _
  refine ⟨(),0,1,?_⟩
  change throat 0 ≠ throat 1
  norm_num [throat,orbit]

abbrev rotorArena : Arena where
  signature := rotorSignature
  Law observer := ∀ n : ℕ, (observer.readout () () n).den=2*25^n ∧
    ∀ m, throat m=throat n ↔ m=n

private theorem erased_fails : ¬ rotorArena.Law erased := by
  intro law
  have bad := (law 0).1
  change (0:ℚ).den = 2*25^0 at bad
  norm_num at bad

def registrationEvidence : Registration rotorArena (type_of% (@reduced_throat_denominator)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@reduced_throat_denominator, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity rotorArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reduced_throat_denominator) (Realization rotorSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.FiveRotorThroatClock.reduced_throat_denominator.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.FiveRotorThroatClock.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rotorArena⟩
  objectArena := .source ⟨rotorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rotorArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rotorSignature (fun _ _ n => throat n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the exact rational throat reading at the input index.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.FiveRotorThroatClock
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.FiveRotorThroatClock
