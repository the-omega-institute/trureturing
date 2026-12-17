/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBottleBranchValues
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBottleBranchValues
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The four bottle cone points each have twelve lifts of local degree two. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleCapCoordinates
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleCapGluing
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalSurfaceCells

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set

def bottleVertex (v : Vertex) : BaseOctantSpace :=
  Quot.mk BaseGlue ((baseCorner (v,0)).1,cornerUnit (baseCorner (v,0)).2)

private theorem base_quarter_apex_is_corner (v : Vertex) (i : Fin 6) :
    baseQuarterChart v (i,quarterApex) = ((baseCorner (v,i)).1,cornerUnit (baseCorner (v,i)).2) := by
  have uv := base_quarter_coordinates v i quarterApex
  exact Prod.ext rfl (by
    have corner := two_zero_transverse_coordinates _ (orientedLinkCoordinates v i) uv.1 uv.2
    rwa [oriented_link_coordinate_center] at corner)

private theorem base_apex_eq_vertex (v : Vertex) :
    (base_quarter_cap_homeomorphism v baseFilledApex).val = bottleVertex v := by
  change Quot.mk BaseGlue (baseQuarterChart v (0,quarterApex)) = bottleVertex v
  rw [base_quarter_apex_is_corner]
  rfl

private theorem corner_image_is_bottle_vertex (f : Face) (j : Corner) :
    Quot.mk BaseGlue (f,cornerUnit j) = bottleVertex (vertices f j) := by
  let v := vertices f j
  have incidence : ∀ f : Face, ∀ j : Corner, ∃ i : Fin 6, baseCorner (vertices f j,i) = (f,j) := by
    decide +kernel
  obtain ⟨i,idx⟩ := incidence f j
  have w : baseQuarterChart v (i,quarterApex) = (f,cornerUnit j) := by
    rw [base_quarter_apex_is_corner]
    exact congrArg (fun a : Face × Corner => (a.1,cornerUnit a.2)) idx
  calc
    Quot.mk BaseGlue (f,cornerUnit j) = baseQuarterMap v (Quot.mk BaseQuarterGlue (i,quarterApex)) :=
      congrArg (Quot.mk BaseGlue) w.symm
    _ = baseQuarterMap v baseFilledApex :=
      congrArg (baseQuarterMap v) (base_model_apex_identifies i)
    _ = bottleVertex v := base_apex_eq_vertex v

theorem bottle_vertex_weight (v w : Vertex) : baseWeight v (bottleVertex w) =
    if v = w then 1 else 0 := by
  classical
  let f := (baseCorner (w,0)).1
  let j := (baseCorner (w,0)).2
  have correct : vertices f j = w := base_corner_vertex w 0
  change rawBaseWeight v (f,cornerUnit j) = _
  by_cases same : v = w
  · rw [ite_eq_left same,base_weight_matches_corner (f,cornerUnit j) v j (correct.trans same.symm)]
    exact (chart_corner_coordinate j j).trans (ite_eq_left rfl)
  · rw [ite_eq_right same]
    unfold rawBaseWeight
    apply Finset.sum_eq_zero
    intro i _
    by_cases atI : vertices f i = v
    · rw [ite_eq_left atI]
      change (cornerUnit j).val i = 0
      rw [chart_corner_coordinate,ite_eq_right]
      intro eq
      exact same (atI.symm.trans (eq ▸ correct))
    · rw [ite_eq_right atI]

theorem bottle_vertex_injective : Function.Injective bottleVertex := by
  intro v w equal
  by_contra different
  have weights := congrArg (baseWeight v) equal
  rw [bottle_vertex_weight,bottle_vertex_weight,ite_eq_left rfl,ite_eq_right different] at weights
  norm_num at weights

theorem base_corner_images_eq : baseCornerImages = range bottleVertex := by
  ext p
  constructor
  · rintro ⟨⟨f,j⟩,rfl⟩
    exact ⟨vertices f j,(corner_image_is_bottle_vertex f j).symm⟩
  · rintro ⟨v,rfl⟩
    exact ⟨baseCorner (v,0),rfl⟩

private theorem projection_of_axis_rep (axis : Corner) (sign : Bool) (w : AxisRepresentatives axis sign) :
    baseOctantProjection (axisRepresentativePoint axis sign w).val = bottleVertex w.1 := rfl

private def representativeOfBaseVertex (v : Vertex) (w : ActualLinkClass v) : VertexCellIndex :=
  ⟨actualOutputAxis v w,⟨v,⟨w,rfl⟩⟩⟩

private theorem base_index_representative_fiber (v : Vertex) (w : ActualLinkClass v) :
    baseOctantProjection (vertexCell (representativeOfBaseVertex v w)) = bottleVertex v := rfl

private theorem every_lift_of_a_bottle_vertex_is_axis (v : Vertex) (x : CompletedFrameSpace)
    (overVertex : baseOctantProjection x = bottleVertex v) :
    ∃ axis sign, completedDevelopment x = signedUnit axis sign := by
  obtain ⟨a,raw,equal⟩ := base_can_choose_raw_representative
    ((baseCorner (v,0)).1,cornerUnit (baseCorner (v,0)).2) x overVertex
  have coords := congrArg Prod.snd raw
  change a.2 = cornerUnit (baseCorner (v,0)).2 at coords
  let k := (baseCorner (v,0)).2
  refine ⟨a.1.val.2.1 k,a.1.val.2.2 k,?_⟩
  rw [← equal]
  change a.2 = cornerUnit k at coords
  change inSphere a.1 a.2 = _
  rw [coords]
  exact developed_corner_value a.1 k

private noncomputable def bottleVertexLiftEquiv (v : Vertex) :
    ActualLinkClass v ≃ {x : CompletedFrameSpace // baseOctantProjection x = bottleVertex v} := by
  let image (w : ActualLinkClass v) :
      {x : CompletedFrameSpace // baseOctantProjection x = bottleVertex v} :=
    ⟨vertexCell (representativeOfBaseVertex v w),base_index_representative_fiber v w⟩
  refine Equiv.ofBijective image ⟨?_,?_⟩
  · intro a b same
    have pointEqual : vertexCell (representativeOfBaseVertex v a) =
        vertexCell (representativeOfBaseVertex v b) :=
      congrArg (fun y : {x : CompletedFrameSpace // baseOctantProjection x = bottleVertex v} => y.val) same
    have indices := vertex_cell_injective pointEqual
    have roots : (⟨v,a⟩ : Σ v : Vertex, ActualLinkClass v) = ⟨v,b⟩ := by
      let project : VertexCellIndex → Σ v : Vertex, ActualLinkClass v :=
        fun z => ⟨z.2.1,z.2.2.val⟩
      exact congrArg project indices
    exact eq_of_heq (Sigma.ext_iff.mp roots).2
  · rintro ⟨x,hx⟩
    obtain ⟨axis,sign,atAxis⟩ := every_lift_of_a_bottle_vertex_is_axis v x hx
    obtain ⟨w,hw⟩ := (axisRepresentative_bijective axis sign).2 ⟨x,atAxis⟩
    have points : (axisRepresentativePoint axis sign w).val = x := congrArg Subtype.val hw
    have label : w.1 = v := bottle_vertex_injective <|
      (projection_of_axis_rep axis sign w).symm.trans ((congrArg baseOctantProjection points).trans hx)
    rcases w with ⟨u,⟨r,output⟩⟩
    change u = v at label
    subst u
    have key : representativeOfBaseVertex v r = ⟨(axis,sign),⟨v,⟨r,output⟩⟩⟩ := by
      apply Sigma.ext
      · exact output
      · cases output
        rfl
    exact ⟨r,Subtype.ext ((congrArg vertexCell key).trans points)⟩

private theorem branch_disk_on_bottle_fiber (v : Vertex) (p : CompletedFrameSpace)
    (overVertex : baseOctantProjection p = bottleVertex v) :
    ∃ (axis : Corner) (sign : Bool),
      completedDevelopment p = signedUnit axis sign ∧
      IsOpen (capComponent axis sign p) ∧ IsOpen (baseCap v) ∧
      ∃ (source : capComponent axis sign p ≃ₜ SignedHalfDiamond) (target : baseCap v ≃ₜ SignedHalfDiamond),
        ∀ x, ∃ inside : baseOctantProjection x.val ∈ baseCap v,
          target ⟨baseOctantProjection x.val,inside⟩ = radialConeTwo (source x) := by
  obtain ⟨axis,sign,axisImage⟩ := every_lift_of_a_bottle_vertex_is_axis v p overVertex
  obtain ⟨w,same⟩ := (axisRepresentative_bijective axis sign).2 ⟨p,axisImage⟩
  have pointEqual : (axisRepresentativePoint axis sign w).val = p := congrArg Subtype.val same
  have vertexEqual : w.1 = v := bottle_vertex_injective <|
    (projection_of_axis_rep axis sign w).symm.trans ((congrArg baseOctantProjection pointEqual).trans overVertex)
  refine ⟨axis,sign,axisImage,?_⟩
  rw [← pointEqual,← vertexEqual]
  exact actual_filled_base_projection_is_degree_two axis sign w

/-- The actual bottle quotient has four different cone points. Each of those
points has twelve lifts in the filled surface, each with local degree two. -/
theorem spherical_development_bottle_branch_fibers :
    Nonempty (baseCornerImages ≃ Fin 4) ∧
    ∀ v : Vertex,
      Nonempty ({x : CompletedFrameSpace // baseOctantProjection x = bottleVertex v} ≃ Fin 12) ∧
      ∀ (p : CompletedFrameSpace), baseOctantProjection p = bottleVertex v →
        ∃ (axis : Corner) (sign : Bool),
          completedDevelopment p = signedUnit axis sign ∧
          IsOpen (capComponent axis sign p) ∧ IsOpen (baseCap v) ∧
          ∃ (source : capComponent axis sign p ≃ₜ SignedHalfDiamond) (target : baseCap v ≃ₜ SignedHalfDiamond),
            ∀ x, ∃ inside : baseOctantProjection x.val ∈ baseCap v,
              target ⟨baseOctantProjection x.val,inside⟩ = radialConeTwo (source x) := by
  constructor
  · let toImage (v : Vertex) : baseCornerImages := ⟨bottleVertex v,base_corner_images_eq ▸ mem_range_self v⟩
    have one : Function.Injective toImage :=
      fun _ _ eq => bottle_vertex_injective (congrArg Subtype.val eq)
    have all : Function.Surjective toImage := by
      rintro ⟨p,inside⟩
      rw [base_corner_images_eq] at inside
      obtain ⟨v,rfl⟩ := inside
      exact ⟨v,rfl⟩
    exact ⟨(Equiv.ofBijective toImage ⟨one,all⟩).symm⟩
  · intro v
    have count : ∀ v : Vertex, Fintype.card (ActualLinkClass v) = 12 := by decide +kernel
    exact ⟨⟨(bottleVertexLiftEquiv v).symm.trans ((Fintype.equivFin _).trans (finCongr (count v)))⟩,
      branch_disk_on_bottle_fiber v⟩

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
