import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint
open _root_.D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions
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
  Law observer := ∀ p : ℍ[ℝ], Quaternion.normSq p ≠ 0 → fingerprintLaw p (observer.readout () ())

private theorem erased_fails : ¬coaxialArena.Law erased := by
  intro law
  have bad := (law 1 (by norm_num)).1 xAxis (by norm_num [squared,xAxis]) |>.1
  change (0:ℝ)=1-2*perpendicular 1 xAxis/Quaternion.normSq 1 at bad
  norm_num [perpendicular,xAxis] at bad

def registrationEvidence : Registration coaxialArena (type_of% (@coaxial_fingerprint)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@coaxial_fingerprint, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity coaxialArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coaxial_fingerprint) (Realization coaxialSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint.coaxial_fingerprint.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint.registrationEvidence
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
    owner := `D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint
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

end Reg.D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint
