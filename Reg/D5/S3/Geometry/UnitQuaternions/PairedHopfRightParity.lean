import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.PairedHopfRightParity
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.PairedHopfRightParity
open _root_.D5.S3.Geometry.UnitQuaternions.PairedHopfRightParity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Gate sign)
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance (Axis)

abbrev poleSignature :=
  SingleDependentReadout.signature Axis (fun _ => Gate) (fun _ => ℝ)

def measured : Realization poleSignature :=
  realize poleSignature (fun _ e p => overlap e p) (fun e => nomatch e)

def erased : Realization poleSignature :=
  realize poleSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def pole : Axis := ![0,1,0]
private def positive : Gate := ((true,true,true),(true,true,true))
private def negative : Gate := ((true,true,true),(true,true,false))

private theorem depends : ObservationalDependence poleSignature measured := by
  intro _
  refine ⟨pole, positive, negative, ?_⟩
  intro h
  change overlap pole positive = overlap pole negative at h
  have row := (paired_hopf_right_parity pole).1
  rw [row positive, row negative] at h
  norm_num [pole,positive,negative,energy,parity,sign,cosine] at h

abbrev poleArena : Arena where
  signature := poleSignature
  Law observer := ∀ n, overlapLaw n (observer.readout () n)

private theorem erased_fails : ¬poleArena.Law erased := by
  intro law
  have h := (law pole).1 positive
  change (0:ℝ) = _ at h
  norm_num [pole,positive,energy,parity,sign,cosine] at h

def registrationEvidence : Registration poleArena (type_of% (@paired_hopf_right_parity)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@paired_hopf_right_parity, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity poleArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_hopf_right_parity) (Realization poleSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PairedHopfRightParity.paired_hopf_right_parity.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PairedHopfRightParity.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨poleArena⟩
  objectArena := .source ⟨poleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source poleArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize poleSignature (fun _ e p => overlap e p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The same pole is held fixed while the shared two-sided address varies.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PairedHopfRightParity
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

end Reg.D5.S3.Geometry.UnitQuaternions.PairedHopfRightParity
