import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.BilateralTiltGram
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.BilateralTiltGram
open _root_.D5.S3.Geometry.UnitQuaternions.BilateralTiltGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
open scoped Quaternion

abbrev gateSignature := SingleDependentReadout.signature Bool (fun _ => Input) (fun _ => ℍ[ℝ])

def measured : Realization gateSignature :=
  realize gateSignature (fun _ n p => read n p) (fun e => nomatch e)

def erased : Realization gateSignature :=
  realize gateSignature (fun _ _ _ => ⟨1/2,0,0,0⟩) (fun e => nomatch e)

private def first : Gate := ((true,true,true),(true,true,true))
private def second : Gate := ((false,true,true),(true,true,true))

private theorem depends : ObservationalDependence gateSignature measured := by
  intro _
  refine ⟨false,(first,second,0),(first,second,1),?_⟩
  intro same
  have h := congrArg (fun q : ℍ[ℝ] => q.re) same
  change (compareGates false first second 0).re = (compareGates false first second 1).re at h
  norm_num [compareGates,first,second,run,unit,sign] at h

abbrev gateArena : Arena where
  signature := gateSignature
  Law observer := ∀ n, comparisonLaw n (observer.readout () n)

private theorem erased_fails : ¬gateArena.Law erased := by
  intro law
  have bad := (law false).1 first second (by decide)
  rcases bad with floor | ⟨zero,_⟩
  · change 1 ≤ sqLength (⟨1/2,0,0,0⟩ : ℍ[ℝ]) at floor
    norm_num [sqLength,dot] at floor
  · change sqLength (⟨1/2,0,0,0⟩ : ℍ[ℝ]) = 0 at zero
    norm_num [sqLength,dot] at zero

def registrationEvidence : Registration gateArena (type_of% (@bilateral_tilt_gram)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@bilateral_tilt_gram, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity gateArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bilateral_tilt_gram) (Realization gateSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.BilateralTiltGram.bilateral_tilt_gram.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.BilateralTiltGram.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨gateArena⟩
  objectArena := .source ⟨gateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gateArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gateSignature (fun _ n p => read n p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The observed real quaternion difference varies with the two addresses and input on the chosen comparison sheet.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.BilateralTiltGram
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

end Reg.D5.S3.Geometry.UnitQuaternions.BilateralTiltGram
