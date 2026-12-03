import D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame
noncomputable section
open _root_.D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Quaternion
open Quaternion

abbrev signature := Reg.Support.SingleDependentReadout.signature Spin
  (fun _ => Spin) (fun _ => Tensor × Tensor)

def actual : Realization signature :=
  realize signature (fun _ _ r => profile r) (fun e => nomatch e)

/-- The alternative instrument returns the two reference tensors for every state. -/
def blind : Realization signature :=
  realize signature (fun _ q _ => profile q) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ q r, FrameLaw q r (R.readout () q r)

private def refSpin : Spin := ⟨1,by simp⟩
private def iSpin : Spin := ⟨⟨0,1,0,0⟩,by norm_num [Quaternion.normSq_def']⟩

private theorem collision_impossible : ¬ FrameLaw refSpin iSpin (profile refSpin) := by
  intro h
  have zero : distSq (measured refSpin) (profile refSpin).1 +
      distSq (measured (calibrated refSpin)) (profile refSpin).2 = 0 := by simp [distSq,profile]
  rcases h.2.2.2.2.mp zero with eq | eq <;>
    have bad := congrArg (fun x : ℍ[ℝ] => x.imI) eq <;> norm_num [iSpin,refSpin] at bad

private theorem blind_fails : ¬arena.Law blind :=
  fun h => collision_impossible (h refSpin iSpin)

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨refSpin,refSpin,iSpin,?_⟩
  change profile refSpin ≠ profile iSpin
  intro eq
  exact collision_impossible (eq.symm ▸ quartic_frame_law refSpin iSpin)

def evidence : Registration arena (type_of% @quartic_frame_law) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨quartic_frame_law,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@quartic_frame_law) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => profile r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame
