import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing
open _root_.D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open _root_.D5.S3.Observer.Conditioning.PrimeTripleHarmonicIdentification (Resonance)

abbrev harmonicSignature := SingleDependentReadout.signature ℝ (fun _ => Install) (fun _ => Report)

def measured : Realization harmonicSignature :=
  realize harmonicSignature (fun _ a s => read a s) (fun e => nomatch e)

def erased : Realization harmonicSignature :=
  realize harmonicSignature (fun _ a s => ((read a s).1, fun _ => 0)) (fun e => nomatch e)

private def signal : Resonance := ⟨2,by decide,1,by decide,0⟩
private def one : Install := ⟨signal,1,by decide,by decide⟩
private def three : Install := ⟨signal,3,by decide,by decide⟩

private theorem depends : ObservationalDependence harmonicSignature measured := by
  intro _
  refine ⟨0,one,three,?_⟩
  intro eq
  have h := congrArg Prod.fst eq
  change firstIndex (atOrigin 0 one) = firstIndex (atOrigin 0 three) at h
  norm_num [firstIndex,stride,atOrigin,one,three,signal] at h

abbrev harmonicArena : Arena where
  signature := harmonicSignature
  Law observer := ∀ offset, spacingLaw offset (observer.readout () offset)

private theorem erased_fails : ¬harmonicArena.Law erased := by
  intro law
  have clauses := (law 0).1 one
  have first := clauses.2.1
  have same := clauses.2.2.2.2 (0 : Fin 3)
  change sample (atOrigin 0 one) (read 0 one).1 ≠ 0 at first
  change (0 : ℝ) = sample (atOrigin 0 one) ((0+1)*(read 0 one).1) at same
  exact first (by simpa using same.symm)

def registrationEvidence : Registration harmonicArena (type_of% (@primitive_prime_harmonic_spacing)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@primitive_prime_harmonic_spacing, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity harmonicArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@primitive_prime_harmonic_spacing) (Realization harmonicSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing.primitive_prime_harmonic_spacing.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing.registrationEvidence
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
  -- The report contains the first positive detected order and three readings at its multiples.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing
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

end Reg.D5.S3.Observer.Conditioning.PrimitivePrimeHarmonicSpacing
