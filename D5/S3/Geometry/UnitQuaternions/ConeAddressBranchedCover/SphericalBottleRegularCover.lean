/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBottleRegularCover
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBottleRegularCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Forgetting the frame gives a twenty-four-sheeted cover away from the bottle vertices. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set
open Set Relation Topology
open Set Topology

abbrev BaseChartPoint := Face × PositiveOctant

inductive BaseGlue : BaseChartPoint → BaseChartPoint → Prop
  | edge (e : Edge) (x y : PositiveOctant) (start finish : ℝ)
      (low : x.val = edgeAxis (lowerCorners e) start finish)
      (high : y.val = edgeAxis (upperCorners e) start finish) :
      BaseGlue (lowerFace e,x) (upperFace e,y)

/-- The Klein-bottle octant quotient carries the given edge labels
with the compatible developing-frame coordinate forgotten. -/
abbrev BaseOctantSpace := Quot BaseGlue

private def forgetChartFrame (x : ChartPoint) : BaseChartPoint :=
  (x.1.val.1,x.2)

private theorem gluing_projects_to_base {a b : ChartPoint} (h : GluePoints a b) :
    BaseGlue (forgetChartFrame a) (forgetChartFrame b) := by
  cases h with
  | edge e p q t u transition hl hu x y start finish hx hy =>
    exact BaseGlue.edge e x y start finish hx hy

/-- Projection of the lifted octants to the actual bottle gluing. -/
def baseOctantProjection : CompletedFrameSpace → BaseOctantSpace :=
  Quot.lift (fun x => Quot.mk BaseGlue (forgetChartFrame x))
    (fun _ _ related => Quot.sound (gluing_projects_to_base related))

private theorem base_octant_projection_continuous : Continuous baseOctantProjection := by
  apply continuous_quot_lift
  apply continuous_quot_mk.comp
  apply continuous_sigma
  intro chart
  change Continuous (fun x : PositiveOctant => (chart.val.1,x))
  exact continuous_const.prodMk continuous_id

private theorem base_edge_Graph (e : Edge) (x : PositiveOctant)
    (zero : x.val (transverse (lowerCorners e)) = 0) :
    BaseGlue (lowerFace e,x) (upperFace e,renameOctant (lowerToUpper e) x) := by
  let lo := x.val (lowerCorners e false)
  let hi := x.val (lowerCorners e true)
  have first : x.val = edgeAxis (lowerCorners e) lo hi := by
    funext j
    rcases lower_endpoints_and_transverse e j with rfl | rfl | rfl
    · simp [edgeAxis,lo]
    · simp [edgeAxis,hi,(edge_endpoints_distinct.1 e)]
    · rw [zero]
      simp [edgeAxis,(lower_transverse_off_ends e).1,(lower_transverse_off_ends e).2]
  refine BaseGlue.edge e x (renameOctant (lowerToUpper e) x) lo hi first ?_
  funext j
  change x.val (lowerToUpper e j) = _
  rw [first]
  exact upper_axis_reindexes e lo hi j

private theorem direct_base_edge_lift {b c : BaseChartPoint} (glue : BaseGlue b c) :
    ∀ a : ChartPoint, forgetChartFrame a = b →
      ∃ d : ChartPoint, forgetChartFrame d = c ∧ GluePoints a d := by
  cases glue with
  | edge e x y s t low high =>
    rintro ⟨⟨⟨f,p,sgn⟩,grade⟩,z⟩ same
    change (f,z) = (lowerFace e,x) at same
    have face := (Prod.mk.inj same).1
    have point := (Prod.mk.inj same).2
    subst f z
    let w : FrameAt (chartParity (lowerFace e)) := ⟨(p,sgn),grade⟩
    refine ⟨⟨chartAt (upperFace e) (advance e w),y⟩,rfl,?_⟩
    exact GluePoints.edge e p (lowerToUpper e) sgn (reverses (upperCorners e))
      (lower_to_upper_frame e) grade (advance e w).property x y s t low high

private theorem opposite_base_edge_lift {b c : BaseChartPoint} (glue : BaseGlue b c) :
    ∀ d : ChartPoint, forgetChartFrame d = c →
      ∃ a : ChartPoint, forgetChartFrame a = b ∧ GluePoints a d := by
  cases glue with
  | edge e x y s t low high =>
    rintro ⟨⟨⟨f,p,sgn⟩,grade⟩,z⟩ same
    change (f,z) = (upperFace e,y) at same
    have face := (Prod.mk.inj same).1
    have point := (Prod.mk.inj same).2
    subst f z
    let w : FrameAt (chartParity (upperFace e)) := ⟨(p,sgn),grade⟩
    let v := retreat e w
    refine ⟨⟨chartAt (lowerFace e) v,x⟩,rfl,?_⟩
    have existsGlue : GluePoints ⟨chartAt (lowerFace e) v,x⟩
        ⟨chartAt (upperFace e) (advance e v),y⟩ :=
      GluePoints.edge e v.val.1 (lowerToUpper e) v.val.2 (reverses (upperCorners e))
        (lower_to_upper_frame e) v.property (advance e v).property x y s t low high
    change GluePoints ⟨chartAt (lowerFace e) v,x⟩ ⟨chartAt (upperFace e) w,y⟩
    simpa only [v,advance_retreat] using existsGlue

private theorem lift_base_identification {b c : BaseChartPoint} (h : Relation.EqvGen BaseGlue b c) :
    (∀ a : ChartPoint, forgetChartFrame a = b → ∃ d : ChartPoint,
      forgetChartFrame d = c ∧ Quot.mk GluePoints a = Quot.mk GluePoints d) ∧
    (∀ d : ChartPoint, forgetChartFrame d = c → ∃ a : ChartPoint,
      forgetChartFrame a = b ∧ Quot.mk GluePoints a = Quot.mk GluePoints d) := by
  induction h with
  | rel b c glue =>
    constructor
    · intro a ha
      obtain ⟨d,hd,ad⟩ := direct_base_edge_lift glue a ha
      exact ⟨d,hd,Quot.sound ad⟩
    · intro d hd
      obtain ⟨a,ha,ad⟩ := opposite_base_edge_lift glue d hd
      exact ⟨a,ha,Quot.sound ad⟩
  | refl b =>
    exact ⟨fun a ha => ⟨a,ha,rfl⟩,fun a ha => ⟨a,ha,rfl⟩⟩
  | symm b c old ih =>
    exact ⟨fun a ha => let ⟨d,hd,da⟩ := ih.2 a ha; ⟨d,hd,da.symm⟩,
      fun d hd => let ⟨a,ha,da⟩ := ih.1 d hd; ⟨a,ha,da.symm⟩⟩
  | trans b c d before after first last =>
    constructor
    · intro a ha
      obtain ⟨y,hy,ay⟩ := first.1 a ha
      obtain ⟨z,hz,yz⟩ := last.1 y hy
      exact ⟨z,hz,ay.trans yz⟩
    · intro z hz
      obtain ⟨y,hy,yz⟩ := last.2 z hz
      obtain ⟨a,ha,ay⟩ := first.2 y hy
      exact ⟨a,ha,ay.trans yz⟩

theorem base_can_choose_raw_representative (b : BaseChartPoint) (p : CompletedFrameSpace)
    (eq : baseOctantProjection p = Quot.mk BaseGlue b) :
    ∃ a : ChartPoint, forgetChartFrame a = b ∧ Quot.mk GluePoints a = p := by
  induction p using Quot.inductionOn with
  | _ a =>
    change Quot.mk BaseGlue (forgetChartFrame a) = Quot.mk BaseGlue b at eq
    obtain ⟨d,hd,equal⟩ := (lift_base_identification (Quot.eqvGen_exact eq)).1 a rfl
    exact ⟨d,hd,equal.symm⟩

private theorem projection_image_preimage (s : Set CompletedFrameSpace) :
    Quot.mk BaseGlue ⁻¹' (baseOctantProjection '' s) =
      forgetChartFrame '' (Quot.mk GluePoints ⁻¹' s) := by
  ext b
  constructor
  · rintro ⟨p,hp,eq⟩
    obtain ⟨a,ha,rep⟩ := base_can_choose_raw_representative b p eq
    refine ⟨a,?_,ha⟩
    change Quot.mk GluePoints a ∈ s
    rwa [rep]
  · rintro ⟨a,ha,rfl⟩
    exact ⟨Quot.mk GluePoints a,ha,rfl⟩

private theorem raw_projection_sections (s : Set ChartPoint) (f : Face) :
    (fun x : PositiveOctant => (f,x)) ⁻¹' (forgetChartFrame '' s) =
      ⋃ w : FrameAt (chartParity f), (fun x : PositiveOctant => (⟨chartAt f w,x⟩ : ChartPoint)) ⁻¹' s := by
  ext x
  constructor
  · rintro ⟨⟨⟨⟨g,p,t⟩,grade⟩,y⟩,inside,eq⟩
    change (g,y) = (f,x) at eq
    have face := (Prod.mk.inj eq).1
    have coordinate := (Prod.mk.inj eq).2
    subst g y
    exact mem_iUnion.2 ⟨⟨(p,t),grade⟩,inside⟩
  · intro atX
    obtain ⟨w,hw⟩ := mem_iUnion.1 atX
    exact ⟨⟨chartAt f w,x⟩,hw,rfl⟩

private theorem isOpen_of_base_chart_sections (s : Set BaseChartPoint)
    (localOpen : ∀ f : Face, IsOpen ((fun x : PositiveOctant => (f,x)) ⁻¹' s)) : IsOpen s := by
  have slices : s = ⋃ f : Face, ({f} : Set Face) ×ˢ ((fun x : PositiveOctant => (f,x)) ⁻¹' s) := by
    ext ⟨g,y⟩
    simp
  rw [slices]
  exact isOpen_iUnion fun f => (isOpen_discrete _).prod (localOpen f)

private theorem raw_base_projection_open : IsOpenMap forgetChartFrame := by
  intro s openS
  apply isOpen_of_base_chart_sections
  intro f
  rw [raw_projection_sections]
  exact isOpen_iUnion fun w => openS.preimage continuous_sigmaMk

private theorem raw_base_projection_closed : IsClosedMap forgetChartFrame := by
  intro s closedS
  rw [← isOpen_compl_iff]
  apply isOpen_of_base_chart_sections
  intro f
  rw [preimage_compl,raw_projection_sections,isOpen_compl_iff]
  exact isClosed_iUnion_of_finite fun w => closedS.preimage continuous_sigmaMk

private theorem base_octant_projection_open : IsOpenMap baseOctantProjection := by
  intro s openS
  apply isQuotientMap_quot_mk.isOpen_preimage.mp
  rw [projection_image_preimage]
  exact raw_base_projection_open _ (openS.preimage continuous_quot_mk)

private theorem base_octant_projection_closed : IsClosedMap baseOctantProjection := by
  intro s closedS
  apply isQuotientMap_quot_mk.isClosed_preimage.mp
  rw [projection_image_preimage]
  exact raw_base_projection_closed _ (closedS.preimage continuous_quot_mk)

def baseCornerImages : Set BaseOctantSpace :=
  range (fun a : Face × Corner => Quot.mk BaseGlue (a.1,cornerUnit a.2))

def regularBase : Set BaseOctantSpace := baseCornerImagesᶜ

private theorem two_zero_positive_octant_is_corner (p : PositiveOctant) (i j : Corner)
    (different : i ≠ j) (zeroI : p.val i = 0) (zeroJ : p.val j = 0) :
    ∃ k : Corner, p = cornerUnit k := by
  let s : UnitSphere := ⟨p.val,p.property.1⟩
  obtain ⟨k,sign,image⟩ := two_zero_coordinates_force_axis s i j different zeroI zeroJ
  have nonnegative : 0 ≤ (signedUnit k sign).val k := by
    rw [← image]
    exact p.property.2 k
  have positiveSign : sign = false := by
    cases sign
    · rfl
    · open Classical in
      have value : (signedUnit k true).val k = -1 := by
        change (if k = k then -1 else 0 : ℝ) = -1
        simp
      rw [value] at nonnegative
      linarith
  subst sign
  refine ⟨k,Subtype.ext ?_⟩
  exact congrArg (fun y : UnitSphere => y.val) image

private theorem raw_chart_over_regular_base (b : BaseChartPoint)
    (regular : Quot.mk BaseGlue b ∈ regularBase) :
    (∀ i, 0 < b.2.val i) ∨ ∃ j : Corner, OpenSide b.2 j := by
  by_cases zero : ∃ j, b.2.val j = 0
  · obtain ⟨j,zeroJ⟩ := zero
    refine Or.inr ⟨j,zeroJ,?_⟩
    intro i different zeroI
    obtain ⟨k,equal⟩ := two_zero_positive_octant_is_corner b.2 i j different zeroI zeroJ
    apply regular
    exact ⟨(b.1,k),congrArg (fun p : PositiveOctant => Quot.mk BaseGlue (b.1,p)) equal.symm⟩
  · exact Or.inl fun j => lt_of_le_of_ne (b.2.property.2 j) (fun eq => zero ⟨j,eq.symm⟩)

private theorem identity_from_regular_same_chart_base (a d : ChartPoint)
    (oneFace : a.1.val.1 = d.1.val.1)
    (regular : Quot.mk BaseGlue (forgetChartFrame a) ∈ regularBase)
    (eq : Quot.mk GluePoints a = Quot.mk GluePoints d) : a = d := by
  rcases raw_chart_over_regular_base (forgetChartFrame a) regular with openFace | ⟨k,openEdge⟩
  · exact interior_chart_point_injective a d (fun i => (openFace i).ne') eq
  · have side : OpenSide a.2 k := openEdge
    cases phase : chartParity a.1.val.1
    · obtain ⟨b,_,glue,classify⟩ := open_side_class_two_points a k phase side
      rcases (classify d).1 eq.symm with same | other
      · exact same.symm
      · have otherPhase := (glued_face_phases glue).2
        rw [← other,← oneFace,phase] at otherPhase
        cases otherPhase
    · obtain ⟨b,_,glue⟩ := upper_open_side_has_neighbor a k phase side
      obtain ⟨j,otherSide⟩ := lower_neighbor_is_open side glue
      have bPhase := (glued_face_phases glue).1
      obtain ⟨c,_,pair,classify⟩ := open_side_class_two_points b j bPhase otherSide
      rcases (classify a).1 (Quot.sound glue).symm with impossible | same
      · have bUpper := phase
        rw [impossible,bPhase] at bUpper
        cases bUpper
      · rcases (classify d).1 (eq.symm.trans (Quot.sound glue).symm) with impossible | other
        · have faces : chartParity d.1.val.1 = true := by rwa [← oneFace]
          rw [impossible,bPhase] at faces
          cases faces
        · exact same.trans other.symm

private theorem frame_count_at_face (f : Face) : Fintype.card (FrameAt (chartParity f)) = 24 := by
  cases h : chartParity f <;> decide +kernel

/-- Every point away from the original vertices of the bottle, including
identified open edges, has exactly twenty-four lifts in the completed gluing. -/
private theorem regular_bottle_projection_fiber :
    ∀ p ∈ regularBase,
      Nonempty ({x : CompletedFrameSpace // baseOctantProjection x = p} ≃ Fin 24) := by
  intro p
  obtain ⟨⟨f,x⟩,rfl⟩ := Quot.exists_rep p
  intro regular
  let toFiber (w : FrameAt (chartParity f)) :
      {lift : CompletedFrameSpace // baseOctantProjection lift = Quot.mk BaseGlue (f,x)} :=
    ⟨Quot.mk GluePoints ⟨chartAt f w,x⟩,rfl⟩
  have injection : Function.Injective toFiber := by
    intro w u h
    have same := identity_from_regular_same_chart_base ⟨chartAt f w,x⟩ ⟨chartAt f u,x⟩
      rfl regular (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun a : ChartPoint => a.1.val.2) same)
  have surjection : Function.Surjective toFiber := by
    rintro ⟨p,hp⟩
    obtain ⟨⟨⟨⟨g,π,t⟩,grade⟩,y⟩,raw,equal⟩ := base_can_choose_raw_representative (f,x) p hp
    change (g,y) = (f,x) at raw
    have face := (Prod.mk.inj raw).1
    have coords := (Prod.mk.inj raw).2
    subst g y
    exact ⟨⟨(π,t),grade⟩,Subtype.ext equal⟩
  exact ⟨(Equiv.ofBijective toFiber ⟨injection,surjection⟩).symm.trans
    ((Fintype.equivFin _).trans (finCongr (frame_count_at_face f)))⟩

private theorem fiber_projection_injective_in_neighborhood (U : Set CompletedFrameSpace)
    (raw_open : ∀ a b : ChartPoint, Quot.mk GluePoints a ∈ U → Quot.mk GluePoints b ∈ U →
      forgetChartFrame a = forgetChartFrame b → a = b) :
    InjOn baseOctantProjection U := by
  intro x memX y memY equal
  obtain ⟨a,rfl⟩ := Quot.exists_rep x
  have sameBase : baseOctantProjection y = Quot.mk BaseGlue (forgetChartFrame a) := equal.symm
  obtain ⟨b,raw,asY⟩ := base_can_choose_raw_representative _ y sameBase
  have inside : Quot.mk GluePoints b ∈ U := by rwa [asY]
  exact (congrArg (Quot.mk GluePoints) (raw_open a b memX inside raw.symm)).trans asY

private theorem cover_on_interior (a : ChartPoint) : InjOn baseOctantProjection (interiorOfChart a.1) := by
  apply fiber_projection_injective_in_neighborhood
  intro x y memX memY baseEqual
  have raw (z : ChartPoint) (hz : Quot.mk GluePoints z ∈ interiorOfChart a.1) : z.1 = a.1 := by
    obtain ⟨p,strict,represent⟩ := hz
    have whole := interior_chart_point_injective ⟨a.1,p⟩ z (fun i => (strict i).ne') represent
    exact (congrArg Sigma.fst whole).symm
  have frames : x.1 = y.1 := (raw x memX).trans (raw y memY).symm
  have coordinates : x.2 = y.2 := congrArg Prod.snd baseEqual
  cases x
  cases y
  cases frames
  cases coordinates
  rfl

private theorem cover_on_seam (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    InjOn baseOctantProjection (seamRegion e w) := by
  apply fiber_projection_injective_in_neighborhood
  have raw (z : ChartPoint) (hz : Quot.mk GluePoints z ∈ seamRegion e w) : z ∈ seamRegionRaw e w := by
    obtain ⟨⟨chart,p⟩,near,same⟩ := hz
    rcases near with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact first_seam_membership e w p h z same.symm
    · exact second_seam_membership e w p h z same.symm
  intro x y memX memY baseEqual
  have sameFace := congrArg (fun p : Face × _ => p.1) baseEqual
  change x.1.val.1 = y.1.val.1 at sameFace
  have coordinates : x.2 = y.2 := congrArg Prod.snd baseEqual
  have facesDifferent : lowerFace e ≠ upperFace e := by
    intro h
    have parity := congrArg chartParity h
    rw [lower_phase,upper_phase] at parity
    cases parity
  have frames : x.1 = y.1 := by
    rcases raw x memX with ⟨hx,_⟩ | ⟨hx,_⟩ <;> rcases raw y memY with ⟨hy,_⟩ | ⟨hy,_⟩
    · exact hx.trans hy.symm
    · rw [hx,hy] at sameFace
      exact (facesDifferent sameFace).elim
    · rw [hx,hy] at sameFace
      exact (facesDifferent sameFace.symm).elim
    · exact hx.trans hy.symm
  cases x
  cases y
  cases frames
  cases coordinates
  rfl

private theorem local_bottle_open_embedding {U : Set CompletedFrameSpace} (openU : IsOpen U)
    (injective : InjOn baseOctantProjection U) :
    IsOpenEmbedding (U.domRestrict baseOctantProjection) := by
  have cont : Continuous (U.domRestrict baseOctantProjection) :=
    base_octant_projection_continuous.comp continuous_subtype_val
  have openMap : IsOpenMap (U.domRestrict baseOctantProjection) :=
    base_octant_projection_open.comp openU.isOpenMap_subtype_val
  have one : Function.Injective (U.domRestrict baseOctantProjection) :=
    fun x y eq => Subtype.ext (injective x.property y.property eq)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap cont one openMap

private theorem bottle_projection_regular_local :
    IsLocalHomeomorphOn baseOctantProjection (baseOctantProjection ⁻¹' regularBase) := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict (f := baseOctantProjection) _).mpr
  intro p hp
  obtain ⟨a,rfl⟩ := Quot.exists_rep p
  have regular : Quot.mk BaseGlue (forgetChartFrame a) ∈ regularBase := hp
  rcases raw_chart_over_regular_base (forgetChartFrame a) regular with inside | ⟨j,edge⟩
  · have here : Quot.mk GluePoints a ∈ interiorOfChart a.1 := ⟨a.2,inside,rfl⟩
    have openU := open_interior_of_chart a.1
    exact ⟨interiorOfChart a.1,openU.mem_nhds here,local_bottle_open_embedding openU (cover_on_interior a)⟩
  · obtain ⟨e,w,here⟩ := regular_chart_has_seam a j edge
    have openU := seam_region_open e w
    exact ⟨seamRegion e w,openU.mem_nhds here,local_bottle_open_embedding openU (cover_on_seam e w)⟩

/-- The projection to the actual octant Klein bottle is a twenty-four sheet
covering on the complement of the original vertices, including seam points. -/
theorem spherical_development_bottle_regular_cover :
    IsCoveringMapOn baseOctantProjection regularBase ∧
    ∀ p ∈ regularBase, Nonempty ({x : CompletedFrameSpace // baseOctantProjection x = p} ≃ Fin 24) := by
  have : T2Space CompletedFrameSpace := completed_development_hausdorff positive_octant_compact
  refine ⟨base_octant_projection_closed.isCoveringMapOn_of_isLocalHomeomorphOn ?_
    bottle_projection_regular_local,regular_bottle_projection_fiber⟩
  intro p hp
  obtain ⟨fiber⟩ := regular_bottle_projection_fiber p hp
  exact Set.finite_coe_iff.mp (Finite.of_injective fiber fiber.injective)

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
