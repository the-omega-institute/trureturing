import D5.S3.Geometry.UnitQuaternions.TetrahedralMirrorVariance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.TetrahedralMirrorVariance
noncomputable section
open _root_.D5.S3.Geometry.UnitQuaternions.TetrahedralMirrorVariance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Quaternion.Polynomial
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Channel) (fun _ => Normal)

def actual : Realization signature :=
  realize signature (fun _ _ c => readout c) (fun e => nomatch e)

/-- The substituted instrument claims that reflection preserves every polynomial. -/
def blind : Realization signature :=
  realize signature (fun _ _ _ => prediction .meanLoss) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ c, Agrees c (R.readout () () c)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem separated : prediction .meanLoss ≠ prediction .sixth := by
  intro h
  cases h

private theorem blind_fails : ¬arena.Law blind :=
  fun h => separated (h .sixth)

private theorem varies : ObservationalDependence signature actual := by
  intro _
  refine ⟨(),Channel.meanLoss,Channel.sixth,?_⟩
  change readout .meanLoss ≠ readout .sixth
  intro h
  exact separated ((mirror_variance_law .meanLoss).symm.trans (h.trans (mirror_variance_law .sixth)))

def evidence : Registration arena (type_of% @mirror_variance_law) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨mirror_variance_law,blind,blind_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mirror_variance_law) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.TetrahedralMirrorVariance.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.TetrahedralMirrorVariance.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => readout c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.TetrahedralMirrorVariance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.TetrahedralMirrorVariance
