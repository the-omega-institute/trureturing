import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
open _root_.D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open scoped Quaternion

abbrev momentSignature :=
  SingleDependentReadout.signature Experiment (fun _ => Fin 4) (fun _ => Readings)

def measured : Realization momentSignature :=
  realize momentSignature (fun _ e p => momentRead e p) (fun e => nomatch e)

def erased : Realization momentSignature :=
  realize momentSignature (fun _ _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩) (fun e => nomatch e)

private def calibration : Experiment := ⟨1, (true, true, true), 0⟩

private theorem depends : ObservationalDependence momentSignature measured := by
  intro _
  refine ⟨calibration, 0, 1, ?_⟩
  intro h
  change momentRead calibration 0 = momentRead calibration 1 at h
  have eq := congrArg Readings.fullRaw h
  have row := (bilateral_route_moments calibration).1
  rw [(row 0).2.2.2.1, (row 1).2.2.2.1] at eq
  norm_num [calibration] at eq

abbrev momentArena : Arena where
  signature := momentSignature
  Law observer := ∀ e, momentLaw e (observer.readout () e)

private theorem erased_fails : ¬momentArena.Law erased := by
  intro law
  have eq := ((law calibration).1 0).2.2.2.1
  change (0:ℝ) = (if calibration.row = (0:Fin 4) then Quaternion.normSq calibration.displacement / 4 else 0) at eq
  norm_num [calibration] at eq

def registrationEvidence : Registration momentArena (type_of% (@bilateral_route_moments)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@bilateral_route_moments, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity momentArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bilateral_route_moments) (Realization momentSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments.bilateral_route_moments.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨momentArena⟩
  objectArena := .source ⟨momentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source momentArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature (fun _ e p => momentRead e p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The measured coordinates select a column of the moment matrix at a fixed row.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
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

namespace UnitNormSq

open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Address unit sign)

abbrev signature := SingleDependentReadout.signature Unit (fun _ => Address) (fun _ => ℍ[ℝ])

def actual : Realization signature :=
  realize signature (fun _ _ r => unit r) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law observer := ∀ r, Quaternion.normSq (observer.readout () () r) = 1

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (false, true, true), (true, true, true), ?_⟩
  intro h
  have hi := congrArg (fun q : ℍ[ℝ] => q.imI) h
  norm_num [actual, realize, unit, sign] at hi

private theorem erased_fails : ¬arena.Law erased := by
  intro law
  have h := law (true, true, true)
  change Quaternion.normSq (0 : ℍ[ℝ]) = 1 at h
  norm_num at h

def evidence : Registration arena (type_of% (@unit_normSq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unit_normSq, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := varies

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unit_normSq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments.unit_normSq.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments.UnitNormSq.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => unit r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnitNormSq

end Reg.D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
