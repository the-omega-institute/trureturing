import D5.S3.Geometry.UnitQuaternions.HopfBilinearEight
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.HopfBilinearEight
noncomputable section
open _root_.D5.S3.Geometry.UnitQuaternions.HopfBilinearEight
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Quaternion
open Quaternion

abbrev signature := Reg.Support.SingleDependentReadout.signature State
  (fun _ => State) (fun _ => Fin 8 → ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ r => profile r) (fun e => nomatch e)

/-- The alternative instrument returns the eight reference readings for every state. -/
def blind : Realization signature :=
  realize signature (fun _ q _ => profile q) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ q r, JointLaw q r (R.readout () q r)

private def e0 : UnitVec := ⟨![1,0,0],by norm_num [energy,Fin.sum_univ_three]⟩
private def e1 : UnitVec := ⟨![0,1,0],by norm_num [energy,Fin.sum_univ_three]⟩
private def reference : State := (e0,e0)
private def moved : State := (e0,e1)

private theorem collision_impossible : ¬JointLaw reference moved (profile reference) := by
  intro h
  have eq := h.1.mp rfl
  have bad := congrFun (congrFun eq 0) 0
  norm_num [matrix,outer,reference,moved,e0,e1] at bad

private theorem blind_fails : ¬arena.Law blind :=
  fun h => collision_impossible (h reference moved)

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨reference,reference,moved,?_⟩
  change profile reference ≠ profile moved
  intro eq
  exact collision_impossible (eq.symm ▸ joint_readout_law reference moved)

def evidence : Registration arena (type_of% @joint_readout_law) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨joint_readout_law,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@joint_readout_law) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.HopfBilinearEight.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HopfBilinearEight.evidence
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
    owner := `D5.S3.Geometry.UnitQuaternions.HopfBilinearEight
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
end Reg.D5.S3.Geometry.UnitQuaternions.HopfBilinearEight
