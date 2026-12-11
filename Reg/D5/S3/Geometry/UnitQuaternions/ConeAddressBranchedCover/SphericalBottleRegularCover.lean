import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleBranchValues
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleCapGluing
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Readouts for the projection to the actual Klein bottle. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover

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


private def referenceOctant : PositiveOctant := by
  refine ⟨![3/5,4/5,0],?_,?_⟩
  · change (∑ i : Corner, (![3/5,4/5,0] : Corner → ℝ) i ^ 2) = 1
    norm_num [Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num

private def referenceBase : BaseOctantSpace := Quot.mk BaseGlue (0,referenceOctant)

private theorem reference_base_regular : referenceBase ∈ regularBase := by
  intro mem
  change referenceBase ∈ baseCornerImages at mem
  rw [base_corner_images_eq] at mem
  obtain ⟨v,hv⟩ := mem
  let color := vertices 0 0
  have raw : baseWeight color referenceBase = (3/5 : ℝ) := by
    change baseWeight color (Quot.mk BaseGlue (0,referenceOctant)) = _
    exact base_weight_matches_corner (0,referenceOctant) color 0 rfl
  rw [← hv,bottle_vertex_weight] at raw
  split at raw <;> norm_num at raw

abbrev regularArena : Arena where
  signature := signature
  Law R :=
    let f := R.readout () ()
    IsCoveringMapOn f regularBase ∧
      ∀ p ∈ regularBase, Nonempty ({x : CompletedFrameSpace // f x = p} ≃ Fin 24)

private theorem blank_regular_rejected : ¬ regularArena.Law blank := by
  intro holds
  obtain ⟨equiv⟩ := holds.2 referenceBase reference_base_regular
  have atReference : bottleVertex 0 = referenceBase := (equiv.symm 0).property
  apply reference_base_regular
  rw [← atReference,base_corner_images_eq]
  exact Set.mem_range_self 0

def regularFamily : Registration regularArena (type_of% @spherical_development_bottle_regular_cover) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spherical_development_bottle_regular_cover, blank, blank_regular_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    regularArena.Law actual blank blank_regular_rejected
  dependence := actual_dependence

def regularAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@spherical_development_bottle_regular_cover) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover.regularUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover.regularFamily
  realizationSource := none
  generated := false
  arena := .source ⟨regularArena⟩
  objectArena := .source ⟨regularArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source regularArena ⟨regularFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => baseOctantProjection p)
    (fun impossible => nomatch impossible))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["fn", "arg", "fn", "arg"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["arg", "body", "body", "arg", "fn", "arg", "arg", "body", "fn", "arg", "fn"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover
