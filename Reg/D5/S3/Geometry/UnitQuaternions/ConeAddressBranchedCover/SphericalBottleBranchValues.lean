import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleBranchValues
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleCapCoordinates
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleCapGluing
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Readouts for the projection to the actual Klein bottle. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleBranchValues

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit



noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => CompletedFrameSpace) (fun _ => BaseOctantSpace)

private def actual : Realization signature :=
  realize signature (fun _ _ p => baseOctantProjection p) (fun impossible => nomatch impossible)

private def blank : Realization signature :=
  realize signature (fun _ _ _ => bottleVertex 0) (fun impossible => nomatch impossible)

private theorem zero_one_bottle_vertices_different : bottleVertex 0 ≠ bottleVertex 1 :=
  fun equal => (by decide : (0 : Vertex) ≠ 1) (bottle_vertex_injective equal)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  obtain ⟨e⟩ := (spherical_development_bottle_branch_fibers.2 0).1
  obtain ⟨f⟩ := (spherical_development_bottle_branch_fibers.2 1).1
  let p := e.symm 0
  let q := f.symm 0
  refine ⟨(),p.val,q.val,?_⟩
  intro same
  change baseOctantProjection p.val = baseOctantProjection q.val at same
  exact zero_one_bottle_vertices_different (p.property.symm.trans (same.trans q.property))


abbrev axisArena : Arena where
  signature := signature
  Law R :=
    let f := R.readout () ()
    Nonempty (baseCornerImages ≃ Fin 4) ∧
      ∀ v : Vertex,
        Nonempty ({x : CompletedFrameSpace // f x = bottleVertex v} ≃ Fin 12) ∧
        ∀ (p : CompletedFrameSpace), f p = bottleVertex v →
          ∃ (axis : Corner) (sign : Bool),
            completedDevelopment p = signedUnit axis sign ∧
            IsOpen (capComponent axis sign p) ∧ IsOpen (baseCap v) ∧
            ∃ (source : capComponent axis sign p ≃ₜ SignedHalfDiamond) (target : baseCap v ≃ₜ SignedHalfDiamond),
              ∀ x, ∃ inside : f x.val ∈ baseCap v,
                target ⟨f x.val,inside⟩ = radialConeTwo (source x)

private theorem blank_axis_rejected : ¬ axisArena.Law blank := by
  intro holds
  obtain ⟨e⟩ := (holds.2 1).1
  exact zero_one_bottle_vertices_different (e.symm 0).property

def axisFamily : Registration axisArena (type_of% @spherical_development_bottle_branch_fibers) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spherical_development_bottle_branch_fibers, blank, blank_axis_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    axisArena.Law actual blank blank_axis_rejected
  dependence := actual_dependence

def axisAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@spherical_development_bottle_branch_fibers) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleBranchValues.axisUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleBranchValues.axisFamily
  realizationSource := none
  generated := false
  arena := .source ⟨axisArena⟩
  objectArena := .source ⟨axisArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source axisArena ⟨axisFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => baseOctantProjection p)
    (fun impossible => nomatch impossible))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleBranchValues
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["arg", "body", "fn", "arg", "arg", "fn", "arg", "arg", "body", "fn", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "arg", "body", "domain", "fn", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "arg", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "body", "arg", "body", "body", "fn", "arg", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "arg", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "body", "arg", "body", "body", "arg", "domain", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "arg", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "body", "arg", "body", "body", "arg", "body", "fn", "arg", "arg", "fn", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleBranchValues
