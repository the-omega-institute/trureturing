import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation
open _root_.D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open _root_.D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification (Resonance)

open _root_.D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing (Install)

abbrev harmonicSignature := SingleDependentReadout.signature ℝ (fun _ => Install) (fun _ => Report)

def measured : Realization harmonicSignature :=
  realize harmonicSignature (fun _ d s => read d s) (fun e => nomatch e)

def erased : Realization harmonicSignature :=
  realize harmonicSignature (fun _ _ _ => (0,(0,0),0)) (fun e => nomatch e)

private def signal : Resonance := ⟨2,by decide,1,by decide,0⟩
private def one : Install := ⟨signal,1,by decide,by decide⟩
private def three : Install := ⟨signal,3,by decide,by decide⟩

private theorem depends : ObservationalDependence harmonicSignature measured := by
  intro _
  refine ⟨Real.sqrt 2,one,three,?_⟩
  intro eq
  have h := congrArg Prod.fst eq
  change (1 : ℕ) = 3 at h
  omega

abbrev harmonicArena : Arena where
  signature := harmonicSignature
  Law observer := ∀ d, orientationLaw d (observer.readout () d)

private theorem erased_fails : ¬harmonicArena.Law erased := by
  intro law
  have h := (((law (Real.sqrt 2)).1 irrational_sqrt_two).1 one).1
  exact (Nat.lt_irrefl 0) h

def registrationEvidence : Registration harmonicArena (type_of% (@paired_prime_shutter_orientation)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@paired_prime_shutter_orientation, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity harmonicArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_prime_shutter_orientation) (Realization harmonicSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation.paired_prime_shutter_orientation.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨harmonicArena⟩
  objectArena := .source ⟨harmonicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source harmonicArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize harmonicSignature (fun _ a s => read a s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The report includes the first detected index, both doubled-order readings, and the selected fundamental channel.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.PairedPrimeShutterOrientation
