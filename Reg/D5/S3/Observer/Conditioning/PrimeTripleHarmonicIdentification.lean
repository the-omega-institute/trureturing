import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification
open _root_.D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev harmonicSignature := SingleDependentReadout.signature ℝ (fun _ => Resonance) (fun _ => ℕ → ℝ)

def measured : Realization harmonicSignature :=
  realize harmonicSignature (fun _ a s => primeRead a s) (fun e => nomatch e)

def erased : Realization harmonicSignature :=
  realize harmonicSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def first : Resonance := ⟨2,by decide,2,by decide,0⟩
private def reversed : Resonance := ⟨2,by decide,2,by decide,Real.pi⟩
private def another : Resonance := ⟨3,by decide,2,by decide,0⟩

private theorem depends : ObservationalDependence harmonicSignature measured := by
  intro _
  refine ⟨0,first,reversed,?_⟩
  intro same
  have h := congrFun same 1
  change primeRead 0 first 1 = primeRead 0 reversed 1 at h
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have scale : 0 < Real.sqrt ((1:ℝ)/2^2) := by positivity
  norm_num [primeRead,first,reversed,gain,radius,radiusSq] at h scale
  linarith only [h, logPos]

abbrev harmonicArena : Arena where
  signature := harmonicSignature
  Law observer := ∀ offset, primeLaw offset (observer.readout () offset)

private theorem erased_fails : ¬harmonicArena.Law erased := by
  intro law
  have eq := ((law 0).1 first another).mp (fun _ _ _ => rfl)
  norm_num [identified,first,another] at eq

def registrationEvidence : Registration harmonicArena (type_of% (@prime_triple_harmonic_identification)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@prime_triple_harmonic_identification, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity harmonicArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_triple_harmonic_identification) (Realization harmonicSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification.prime_triple_harmonic_identification.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨harmonicArena⟩
  objectArena := .source ⟨harmonicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source harmonicArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize harmonicSignature (fun _ a s => primeRead a s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The observed harmonic sequence changes with the signal at the calibrated angular offset.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification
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

end Reg.D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification
