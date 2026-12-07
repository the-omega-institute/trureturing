import D5.S3.Geometry.UnitQuaternions.PairedComplexSquareInverse
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.PairedComplexSquareInverse
noncomputable section
open _root_.D5.S3.Geometry.UnitQuaternions.PairedComplexSquareInverse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Quaternion
open Quaternion

abbrev signature := Reg.Support.SingleDependentReadout.signature Spin
  (fun _ => Spin) (fun _ => Block)

def actual : Realization signature :=
  realize signature (fun _ _ r => block r) (fun e => nomatch e)

/-- The alternative instrument returns the reference rotation block for every state. -/
def blind : Realization signature :=
  realize signature (fun _ q _ => block q) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ q r, BlockLaw q r (R.readout () q r)

private def reference : Spin := ⟨(1,0),by norm_num⟩
private def moved : Spin := ⟨(0,1),by norm_num⟩

private theorem collision_impossible : ¬BlockLaw reference moved (block reference) := by
  intro h
  have eq:=congrArg (fun p : Pair => p.1.re) h.1
  norm_num [squares,block,quat,reference,moved] at eq

private theorem blind_fails : ¬arena.Law blind :=
  fun h => collision_impossible (h reference moved)

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨reference,reference,moved,?_⟩
  change block reference ≠ block moved
  intro eq
  exact collision_impossible (eq.symm ▸ plane_block_law reference moved)

def evidence : Registration arena (type_of% @plane_block_law) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨plane_block_law,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@plane_block_law) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.PairedComplexSquareInverse.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PairedComplexSquareInverse.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => block r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PairedComplexSquareInverse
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
end Reg.D5.S3.Geometry.UnitQuaternions.PairedComplexSquareInverse
