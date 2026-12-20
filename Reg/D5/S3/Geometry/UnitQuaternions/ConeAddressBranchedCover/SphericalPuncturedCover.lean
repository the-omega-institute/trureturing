import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalPuncturedCover
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleBranchValues
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration for the projection between the actual punctured spaces. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalPuncturedCover

open Set
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private def edgePoint (swap : Bool) : PositiveOctant := by
  refine ⟨if swap then ![4/5,3/5,0] else ![3/5,4/5,0], ?_, ?_⟩
  · change (∑ j : Corner, (if swap then (![4/5,3/5,0] : Corner → ℝ) else ![3/5,4/5,0]) j ^ 2) = 1
    cases swap <;> norm_num [Fin.sum_univ_three]
  · intro j
    cases swap <;> fin_cases j <;> norm_num

private def basePoint (swap : Bool) : BaseOctantSpace := Quot.mk BaseGlue (0,edgePoint swap)

private theorem edgePoint_weight (swap : Bool) :
    baseWeight (vertices 0 0) (basePoint swap) = if swap then 4/5 else 3/5 := by
  refine (base_weight_matches_corner (0,edgePoint swap) (vertices 0 0) 0 rfl).trans ?_
  cases swap <;> rfl

private theorem basePoint_regular (swap : Bool) : basePoint swap ∈ regularBase := by
  intro mem
  change basePoint swap ∈ baseCornerImages at mem
  rw [base_corner_images_eq] at mem
  obtain ⟨v,hv⟩ := mem
  have read := edgePoint_weight swap
  rw [← hv,bottle_vertex_weight] at read
  cases swap <;> split at read <;> norm_num at read

private def target (swap : Bool) : PuncturedBottle := ⟨basePoint swap,basePoint_regular swap⟩

private theorem distinct_targets : target false ≠ target true := by
  intro h
  have h' := congrArg (fun a : PuncturedBottle => baseWeight (vertices 0 0) a.val) h
  change baseWeight (vertices 0 0) (basePoint false) = baseWeight (vertices 0 0) (basePoint true) at h'
  rw [edgePoint_weight,edgePoint_weight] at h'
  norm_num at h'

private theorem target_lift (swap : Bool) : ∃ x : PuncturedFrameSpace, regularProjection x = target swap := by
  obtain ⟨e⟩ := spherical_development_bottle_regular_cover.2 (basePoint swap) (basePoint_regular swap)
  let x := e.symm 0
  exact ⟨⟨x.val, by change baseOctantProjection x.val ∈ regularBase; exact x.property.symm ▸ basePoint_regular swap⟩, Subtype.ext x.property⟩

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => PuncturedFrameSpace)
    (fun _ => PuncturedBottle)

private def actual : Realization signature :=
  realize signature (fun _ _ p => regularProjection p) (fun impossible => nomatch impossible)

private def blank : Realization signature :=
  realize signature (fun _ _ _ => target false) (fun impossible => nomatch impossible)

abbrev puncturedProjectionArena : Arena where
  signature := signature
  Law R := IsCoveringMap (R.readout () ())

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  obtain ⟨x,hx⟩ := target_lift false
  obtain ⟨y,hy⟩ := target_lift true
  refine ⟨(),x,y,?_⟩
  intro hxy
  change regularProjection x = regularProjection y at hxy
  exact distinct_targets (hx.symm.trans (hxy.trans hy))

private theorem blank_rejected : ¬ puncturedProjectionArena.Law blank := by
  intro covering
  let : PathConnectedSpace PuncturedFrameSpace := punctured_frame_space_path_connected
  let f : PuncturedFrameSpace → PuncturedBottle := fun _ => target false
  have hf : IsCoveringMap f := covering
  have fibers : f ⁻¹' {target false} = (univ : Set PuncturedFrameSpace) := by ext x; simp [f]
  have hdisc : IsDiscrete (univ : Set PuncturedFrameSpace) := by
    rw [← fibers,isDiscrete_iff_discreteTopology]
    exact (hf (target false)).discreteTopology_fiber
  have sub := isPreconnected_univ.isDiscrete_iff_subsingleton.mp hdisc
  obtain ⟨x,hx⟩ := target_lift false
  obtain ⟨y,hy⟩ := target_lift true
  rw [sub (mem_univ x) (mem_univ y),hy] at hx
  exact distinct_targets hx.symm

def puncturedProjectionFamily :
    Registration puncturedProjectionArena (type_of% @regularProjection_cover) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@regularProjection_cover, blank, blank_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    puncturedProjectionArena.Law actual blank blank_rejected
  dependence := actual_dependence

def puncturedProjectionAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@regularProjection_cover) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalPuncturedCover.puncturedProjectionUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalPuncturedCover.puncturedProjectionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨puncturedProjectionArena⟩
  objectArena := .source ⟨puncturedProjectionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source puncturedProjectionArena ⟨puncturedProjectionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => regularProjection p)
    (fun impossible => nomatch impossible))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalPuncturedCover
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["arg"], stateBinder := 0, functionOperand := true, stateOperand := none,
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalPuncturedCover
