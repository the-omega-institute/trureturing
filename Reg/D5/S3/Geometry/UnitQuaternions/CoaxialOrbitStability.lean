import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability
open _root_.D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability
open _root_.D5.S3.Geometry.UnitQuaternions.SharpCoaxialAxisCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions
open _root_.D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint
open scoped Quaternion

abbrev coaxialSignature := SingleDependentReadout.signature Unit (fun _ => ℍ[ℝ] × BlindAxisFidelity.Axis) (fun _ => ℝ)
def measured : Realization coaxialSignature :=
  realize coaxialSignature (fun _ _ p => reading p) (fun e => nomatch e)
def erased : Realization coaxialSignature :=
  realize coaxialSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def xAxis : BlindAxisFidelity.Axis := ![1,0,0]
private def jRotor : ℍ[ℝ] := ⟨0,0,1,0⟩

private theorem depends : ObservationalDependence coaxialSignature measured := by
  intro _
  refine ⟨(),(1,xAxis),(jRotor,xAxis),?_⟩
  change reading (1,xAxis) ≠ reading (jRotor,xAxis)
  norm_num [reading,projection,squared,xAxis,jRotor,Quaternion.normSq_def']

abbrev coaxialArena : Arena where
  signature := coaxialSignature
  Law observer := ∀ ε : ℝ, 0≤ε → stabilityLaw ε (observer.readout () ())

private theorem erased_fails : ¬coaxialArena.Law erased := by
  intro law
  have bad := (law 0 (by norm_num)).1 1 jRotor (by norm_num [jRotor,Quaternion.normSq_def'])
    (by norm_num) (fun _ => by change |(0:ℝ)-0|≤0; norm_num)
  norm_num [orbitSq,jRotor,Quaternion.normSq_def'] at bad

def registrationEvidence : Registration coaxialArena (type_of% (@coaxial_orbit_stability)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@coaxial_orbit_stability, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity coaxialArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coaxial_orbit_stability) (Realization coaxialSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability.coaxial_orbit_stability.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨coaxialArena⟩
  objectArena := .source ⟨coaxialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coaxialArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coaxialSignature (fun _ _ p => reading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the scalar product of the prepared line with its normalized quaternion image.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability
