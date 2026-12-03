import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
open _root_.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev harmonicSignature := SingleDependentReadout.signature ℝ (fun _ => Signal) (fun _ => ℕ → ℝ)

def measured : Realization harmonicSignature :=
  realize harmonicSignature (fun _ a s => harmonic a s) (fun e => nomatch e)

def erased : Realization harmonicSignature :=
  realize harmonicSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def first : Signal := ⟨1,1,0⟩
private def second : Signal := ⟨-1,1,0⟩

private theorem depends : ObservationalDependence harmonicSignature measured := by
  intro _
  refine ⟨0,first,second,?_⟩
  intro same
  have h := congrFun same 1
  change harmonic 0 first 1 = harmonic 0 second 1 at h
  norm_num [harmonic,first,second] at h

abbrev harmonicArena : Arena where
  signature := harmonicSignature
  Law observer := ∀ offset, harmonicLaw offset (observer.readout () offset)

private theorem erased_fails : ¬harmonicArena.Law erased := by
  intro law
  have eq := ((law 0).2.2.1 first second (by norm_num [first]) (by norm_num [first])
    (by norm_num [second]) (by norm_num [second])).mp (fun _ _ _ => rfl)
  norm_num [coordinates,first,second] at eq

def registrationEvidence : Registration harmonicArena (type_of% (@folded_prime_harmonic_inverse)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@folded_prime_harmonic_inverse, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity harmonicArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@folded_prime_harmonic_inverse) (Realization harmonicSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse.folded_prime_harmonic_inverse.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨harmonicArena⟩
  objectArena := .source ⟨harmonicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source harmonicArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize harmonicSignature (fun _ a s => harmonic a s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The observed harmonic sequence changes with the signal at the calibrated angular offset.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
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

end Reg.D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
