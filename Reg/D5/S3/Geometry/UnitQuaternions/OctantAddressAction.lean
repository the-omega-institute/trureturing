import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.OctantAddressAction

namespace Reg.D5.S3.Geometry.UnitQuaternions.OctantAddressAction

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.OctantAddressAction
open _root_.D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame (Vertex)
open _root_.D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry (Digit)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

namespace Coordinates

private abbrev signature :=
  SingleDependentReadout.signature Unit (fun _ => Equiv.Perm (Fin 3)) (fun _ => Face → Face)

private def actual : Realization signature :=
  realize signature (fun _ _ => permuteFace) (fun e => nomatch e)

private def zeroFace : Face := fun _ => ⟨0, 0, 0⟩

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ _ => zeroFace) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : Equiv.Perm (Fin 3)) {L : Nat} (w : Fin L → Digit),
    octantFace (fun j => (w j).map g) = r.readout () () g (octantFace w)

private theorem rejects_constant : ¬ arena.Law constantZero := by
  intro law
  have atRoot := law 1 (fun _ : Fin 0 => (none : Digit))
  have first := congrArg (fun t : Face => (t 0).x) atRoot
  exact (by decide : (1 : Nat) ≠ 0) first

def family : Registration arena (type_of% (@mesh_coordinates_natural)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mesh_coordinates_natural, constantZero, rejects_constant⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_constant
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1, Equiv.swap 0 1, ?_⟩
    intro equal
    have compared := congrArg (fun f : Face → Face => (f (fun _ => ⟨1, 0, 0⟩) 0).x) equal
    exact (by decide : (1 : Nat) ≠ 0) compared

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mesh_coordinates_natural) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantAddressAction.mesh_coordinates_natural.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantAddressAction.Coordinates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => permuteFace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantAddressAction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coordinates

end

end Reg.D5.S3.Geometry.UnitQuaternions.OctantAddressAction
