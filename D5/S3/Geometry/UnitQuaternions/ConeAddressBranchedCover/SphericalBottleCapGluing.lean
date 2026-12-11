/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBottleCapGluing
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The six quarter disks of a bottle cap are glued by the actual edge maps. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalBottleRegularCover

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set
open Set Relation

inductive BaseQuarterGlue : (Fin 6 × HalfQuarterDisk) → (Fin 6 × HalfQuarterDisk) → Prop
  | consecutive (i : Fin 6) (x y : HalfQuarterDisk)
      (outgoing : x.val.val.1 = 0) (incoming : y.val.val.2 = 0)
      (equalRadius : x.val.val.2 = y.val.val.1) :
      BaseQuarterGlue (i,x) (i+1,y)

noncomputable def baseQuarterPoint (v : Vertex) (i : Fin 6) (q : HalfQuarterDisk) :
    SmallCornerCap (baseCorner (v,i)).2 :=
  (small_corner_cap_quarter (baseCorner (v,i)).2 (orientedLinkCoordinates v i)
    (oriented_link_coordinate_center v i)).symm q

noncomputable def baseQuarterChart (v : Vertex) (x : Fin 6 × HalfQuarterDisk) :
    BaseChartPoint :=
  ((baseCorner (v,x.1)).1,(baseQuarterPoint v x.1 x.2).val.val)

theorem base_quarter_coordinates (v : Vertex) (i : Fin 6) (q : HalfQuarterDisk) :
    let point := (baseQuarterPoint v i q).val.val
    let p := orientedLinkCoordinates v i
    point.val (p 1) = q.val.val.1 ∧ point.val (p 2) = q.val.val.2 := by
  let p := orientedLinkCoordinates v i
  let corner := (baseCorner (v,i)).2
  let center := oriented_link_coordinate_center v i
  let h := small_corner_cap_quarter corner p center
  let x := h.symm q
  have invariant := h.apply_symm_apply q
  change h x = q at invariant
  have display := congrArg (fun d : HalfQuarterDisk => d.val.val) invariant
  change (arbitrary_corner_chart corner p center x.val).val = q.val.val at display
  obtain ⟨first,second⟩ := arbitrary_corner_chart_coordinates corner p center x.val
  exact ⟨first.symm.trans (congrArg Prod.fst display),second.symm.trans (congrArg Prod.snd display)⟩

private theorem base_quarters_glue (v : Vertex) (a b : Fin 6 × HalfQuarterDisk)
    (glue : BaseQuarterGlue a b) :
    Quot.mk BaseGlue (baseQuarterChart v a) = Quot.mk BaseGlue (baseQuarterChart v b) := by
  cases glue with
  | consecutive i x y outgoing incoming equalRadius =>
    let low := (baseQuarterPoint v i x).val.val
    let high := (baseQuarterPoint v (i+1) y).val.val
    let e := linkEdges v i
    let p := orientedLinkCoordinates v i
    let q := orientedLinkCoordinates v (i+1)
    let center := low.val (p 0)
    let radius := low.val (p 2)
    have loOff : low.val (p 1) = 0 :=
      (base_quarter_coordinates v i x).1.trans outgoing
    have hiOff : high.val (q 2) = 0 :=
      (base_quarter_coordinates v (i+1) y).2.trans incoming
    have radEq : low.val (p 2) = high.val (q 1) :=
      (base_quarter_coordinates v i x).2.trans
        (equalRadius.trans (base_quarter_coordinates v (i+1) y).1.symm)
    have centerEq : high.val (q 0) = center :=
      (chart_boundary_centers_eq low high p q loOff hiOff radEq).symm
    obtain ⟨side,direct | reverse⟩ := link_boundary_endpoints v i
    · have lowArc := chart_arc_coordinates low p (lowerCorners e) side 2 1
        (by decide) direct.2.1 direct.2.2.1 loOff center radius rfl rfl
      have highArc := chart_arc_coordinates high q (upperCorners e) side 1 2
        (by decide) direct.2.2.2.1 direct.2.2.2.2 hiOff center radius centerEq radEq.symm
      change Quot.mk BaseGlue ((baseCorner (v,i)).1,low) =
        Quot.mk BaseGlue ((baseCorner (v,i+1)).1,high)
      rw [direct.1.1,direct.1.2]
      exact Quot.sound (BaseGlue.edge e low high _ _ lowArc highArc)
    · have lowArc := chart_arc_coordinates low p (upperCorners e) side 2 1
        (by decide) reverse.2.1 reverse.2.2.1 loOff center radius rfl rfl
      have highArc := chart_arc_coordinates high q (lowerCorners e) side 1 2
        (by decide) reverse.2.2.2.1 reverse.2.2.2.2 hiOff center radius centerEq radEq.symm
      change Quot.mk BaseGlue ((baseCorner (v,i)).1,low) =
        Quot.mk BaseGlue ((baseCorner (v,i+1)).1,high)
      rw [reverse.1.1,reverse.1.2]
      exact (Quot.sound (BaseGlue.edge e high low _ _ highArc lowArc)).symm

noncomputable def baseQuarterMap (v : Vertex) : Quot BaseQuarterGlue → BaseOctantSpace :=
  Quot.lift (fun q => Quot.mk BaseGlue (baseQuarterChart v q)) (base_quarters_glue v)

private theorem base_quarter_map_continuous (v : Vertex) : Continuous (baseQuarterMap v) := by
  apply continuous_quot_lift
  apply continuous_quot_mk.comp
  apply (continuous_prod_of_discrete_left (f := baseQuarterChart v)).mpr
  intro i
  have point : Continuous (fun q : HalfQuarterDisk => (baseQuarterPoint v i q).val.val) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp
      (small_corner_cap_quarter (baseCorner (v,i)).2 (orientedLinkCoordinates v i)
        (oriented_link_coordinate_center v i)).symm.continuous
  have fixed : Continuous (fun _ : HalfQuarterDisk => (baseCorner (v,i)).1) := continuous_const
  exact fixed.prodMk point

/-- The geometric projection forgets the frame but preserves every quarter
coordinate and reduces the sector index modulo six. -/
theorem actual_projection_on_branch_quarter (axis : Corner) (sign : Bool)
    (w : AxisRepresentatives axis sign) (i : Fin 12) (q : HalfQuarterDisk) :
    baseOctantProjection (mapLiftedQuarter axis sign w i q).val =
      baseQuarterMap w.1 (Quot.mk BaseQuarterGlue (linkSlotAt i,q)) := by
  have face := rooted_chart_face w.1 w.2.val i (chosenRootChart w.1 w.2.val i)
    (chosen_root_chart_index w.1 w.2.val i)
  change Quot.mk BaseGlue ((chosenRootChart w.1 w.2.val i).val.1,(chosenQuarterPoint w.1 i q).val.val) =
    Quot.mk BaseGlue ((baseCorner (w.1,linkSlotAt i)).1,(baseQuarterPoint w.1 (linkSlotAt i) q).val.val)
  rw [face]
  rfl

private theorem face_vertex_injective : ∀ f : Face, Function.Injective (vertices f) := by
  decide +kernel

theorem base_corner_vertex : ∀ (v : Vertex) (i : Fin 6),
    vertices (baseCorner (v,i)).1 (baseCorner (v,i)).2 = v := by
  decide +kernel

def rawBaseWeight (v : Vertex) (a : BaseChartPoint) : ℝ :=
  ∑ k : Corner, if vertices a.1 k = v then a.2.val k else 0

theorem base_weight_matches_corner (a : BaseChartPoint) (v : Vertex)
    (j : Corner) (atVertex : vertices a.1 j = v) : rawBaseWeight v a = a.2.val j := by
  unfold rawBaseWeight
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left atVertex]
  · intro i _ different
    apply ite_eq_right
    intro same
    exact different (face_vertex_injective _ (same.trans atVertex.symm))
  · simp

private theorem edge_weight_is_endpoints (v : Vertex) (f : Face) (ends : Bool → Corner)
    (distinct : ends true ≠ ends false) (x : PositiveOctant) (a b : ℝ)
    (coords : x.val = edgeAxis ends a b) :
    rawBaseWeight v (f,x) =
      (if vertices f (ends false) = v then a else 0) +
      (if vertices f (ends true) = v then b else 0) := by
  unfold rawBaseWeight
  dsimp only
  rw [coords]
  have split (k : Corner) : (if vertices f k = v then edgeAxis ends a b k else 0) =
      (if k = ends false then if vertices f k = v then a else 0 else 0) +
      (if k = ends true then if vertices f k = v then b else 0 else 0) := by
    by_cases low : k = ends false
    · subst k
      simp [edgeAxis,distinct.symm]
    · by_cases high : k = ends true
      · subst k
        simp [edgeAxis,distinct]
      · simp [edgeAxis,low,high]
  simp only [split,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem raw_base_weight_agrees (v : Vertex) (a b : BaseChartPoint) (glue : BaseGlue a b) :
    rawBaseWeight v a = rawBaseWeight v b := by
  cases glue with
  | edge e x y start finish lx ly =>
    rw [edge_weight_is_endpoints v (lowerFace e) (lowerCorners e)
      (edge_endpoints_distinct.1 e) x _ _ lx,
      edge_weight_is_endpoints v (upperFace e) (upperCorners e)
      (edge_endpoints_distinct.2 e) y _ _ ly,
      edge_glues_matching_vertices e false,edge_glues_matching_vertices e true]

def baseWeight (v : Vertex) : BaseOctantSpace → ℝ :=
  Quot.lift (rawBaseWeight v) (raw_base_weight_agrees v)

private theorem base_weight_continuous (v : Vertex) : Continuous (baseWeight v) := by
  apply continuous_quot_lift
  apply (continuous_prod_of_discrete_left (f := rawBaseWeight v)).mpr
  intro f
  unfold rawBaseWeight
  apply continuous_finsetSum
  intro k _
  by_cases atV : vertices f k = v
  · have coord : Continuous (fun x : PositiveOctant => x.val k) :=
      (continuous_apply (A := fun _ : Corner => ℝ) k).comp continuous_subtype_val
    simpa only [ite_eq_left atV] using coord
  · simpa only [ite_eq_right atV] using (continuous_const : Continuous (fun _ : PositiveOctant => (0 : ℝ)))

def baseRadius (v : Vertex) (p : BaseOctantSpace) : ℝ :=
  ∑ w : Vertex, if w = v then 0 else baseWeight w p

private theorem base_radius_continuous (v : Vertex) : Continuous (baseRadius v) := by
  unfold baseRadius
  apply continuous_finsetSum
  intro w _
  by_cases h : w = v
  · simpa only [ite_eq_left h] using (continuous_const : Continuous (fun _ : BaseOctantSpace => (0 : ℝ)))
  · simpa only [ite_eq_right h] using base_weight_continuous w

theorem radius_in_base_chart (v : Vertex) (a : BaseChartPoint) (j : Corner)
    (atVertex : vertices a.1 j = v) :
    baseRadius v (Quot.mk BaseGlue a) = localTransverseRadius j a.2 := by
  unfold baseRadius localTransverseRadius
  change (∑ w : Vertex, if w = v then 0 else rawBaseWeight w a) = _
  have select (w : Vertex) : (if w = v then 0 else rawBaseWeight w a) =
      ∑ k : Corner, if vertices a.1 k = w then if k = j then 0 else a.2.val k else 0 := by
    by_cases eq : w = v
    · subst w
      rw [ite_eq_left rfl]
      symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases atJ : k = j
      · simp [atJ]
      · have diff : vertices a.1 k ≠ v :=
          fun h => atJ (face_vertex_injective _ (h.trans atVertex.symm))
        simp [diff]
    · rw [ite_eq_right eq]
      unfold rawBaseWeight
      apply Finset.sum_congr rfl
      intro k _
      by_cases atJ : k = j
      · subst k
        simp [atVertex,Ne.symm eq]
      · simp [atJ]
  simp only [select]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [Finset.sum_ite_eq]

def baseCap (v : Vertex) : Set BaseOctantSpace :=
  {p | 0 < baseWeight v p ∧ baseRadius v p < (1/2 : ℝ)}

theorem base_cap_open (v : Vertex) : IsOpen (baseCap v) :=
  (isOpen_lt continuous_const (base_weight_continuous v)).inter
    (isOpen_lt (base_radius_continuous v) continuous_const)

private theorem base_cap_chart_membership (v : Vertex) (a : BaseChartPoint) :
    Quot.mk BaseGlue a ∈ baseCap v ↔
      ∃ j : Corner, vertices a.1 j = v ∧ 0 < a.2.val j ∧ localTransverseRadius j a.2 < 1/2 := by
  constructor
  · rintro ⟨positive,small⟩
    have corner : ∃ j, vertices a.1 j = v := by
      by_contra! noMatch
      change 0 < rawBaseWeight v a at positive
      simp [rawBaseWeight,noMatch] at positive
    obtain ⟨j,atVertex⟩ := corner
    change 0 < rawBaseWeight v a at positive
    rw [base_weight_matches_corner a v j atVertex] at positive
    rw [radius_in_base_chart v a j atVertex] at small
    exact ⟨j,atVertex,positive,small⟩
  · rintro ⟨j,atVertex,positive,small⟩
    constructor
    · change 0 < rawBaseWeight v a
      rw [base_weight_matches_corner a v j atVertex]
      exact positive
    · rw [radius_in_base_chart v a j atVertex]
      exact small

private abbrev RawBaseCap (v : Vertex) := (Quot.mk BaseGlue) ⁻¹' baseCap v

private theorem base_cap_raw_image (v : Vertex) (a : BaseChartPoint) :
    a ∈ RawBaseCap v ↔ ∃ q : Fin 6 × HalfQuarterDisk, baseQuarterChart v q = a := by
  constructor
  · intro mem
    obtain ⟨j,vertex,positive,radius⟩ := (base_cap_chart_membership v a).1 mem
    obtain ⟨⟨actual,i⟩,atA⟩ := baseCorner_bijective.2 (a.1,j)
    have sameVertex : actual = v := by
      have lab := base_corner_vertex actual i
      rw [atA] at lab
      exact lab.symm.trans vertex
    subst actual
    let depth := (baseCorner (v,i)).2
    have atDepth : depth = j := congrArg Prod.snd atA
    let p := orientedLinkCoordinates v i
    let home := small_corner_cap_quarter depth p (oriented_link_coordinate_center v i)
    let x : SmallCornerCap depth :=
      ⟨⟨a.2,by rw [atDepth]; exact positive⟩,by
        change localTransverseRadius depth a.2 < 1/2
        rw [atDepth]
        exact radius⟩
    have face : (baseCorner (v,i)).1 = a.1 :=
      congrArg (fun fc : Face × Corner => fc.1) atA
    refine ⟨(i,home x),Prod.ext face ?_⟩
    change (home.symm (home x)).val.val = a.2
    rw [Homeomorph.symm_apply_apply]
  · rintro ⟨⟨i,q⟩,rfl⟩
    apply (base_cap_chart_membership v _).2
    exact ⟨(baseCorner (v,i)).2,base_corner_vertex v i,
      (baseQuarterPoint v i q).val.property,(baseQuarterPoint v i q).property⟩

private theorem base_quarter_chart_injective (v : Vertex) : Function.Injective (baseQuarterChart v) := by
  rintro ⟨i,q⟩ ⟨j,r⟩ eq
  have face : (baseCorner (v,i)).1 = (baseCorner (v,j)).1 := congrArg (fun a : BaseChartPoint => a.1) eq
  have same : i = j := (link_is_hexagon.1 v) face
  subst j
  have data : (baseQuarterPoint v i q).val.val = (baseQuarterPoint v i r).val.val :=
    congrArg (fun a : BaseChartPoint => a.2) eq
  have point : baseQuarterPoint v i q = baseQuarterPoint v i r := Subtype.ext (Subtype.ext data)
  exact Prod.ext rfl
    ((small_corner_cap_quarter (baseCorner (v,i)).2 (orientedLinkCoordinates v i)
      (oriented_link_coordinate_center v i)).symm.injective point)

private theorem base_quarter_chart_continuous (v : Vertex) : Continuous (baseQuarterChart v) := by
  apply (continuous_prod_of_discrete_left (f := baseQuarterChart v)).mpr
  intro i
  have point : Continuous (fun q : HalfQuarterDisk => (baseQuarterPoint v i q).val.val) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp
      (small_corner_cap_quarter (baseCorner (v,i)).2 (orientedLinkCoordinates v i)
        (oriented_link_coordinate_center v i)).symm.continuous
  have fixed : Continuous (fun _ : HalfQuarterDisk => (baseCorner (v,i)).1) := continuous_const
  exact fixed.prodMk point

private theorem base_quarter_chart_open (v : Vertex) : IsOpenMap (baseQuarterChart v) := by
  intro U openU
  have localOpen (i : Fin 6) :
      IsOpen ((fun q : HalfQuarterDisk => (baseQuarterChart v (i,q))) ''
        {q | (i,q) ∈ U}) := by
    let p := (baseCorner (v,i)).2
    let position := (baseCorner (v,i)).1
    let cap := {x : PositiveOctant | 0 < x.val p}
    let small := {x : cap | localTransverseRadius p x.val < 1/2}
    let h := (small_corner_cap_quarter p (orientedLinkCoordinates v i)
      (oriented_link_coordinate_center v i)).symm
    have openSmall : IsOpen small := by
      apply isOpen_lt _ continuous_const
      unfold localTransverseRadius
      apply continuous_finsetSum
      intro j _
      by_cases same : j = p
      · simpa only [ite_eq_left same] using (continuous_const : Continuous (fun _ : cap => (0 : ℝ)))
      · have coord : Continuous (fun x : cap => x.val.val j) :=
          (continuous_apply (A := fun _ : Corner => ℝ) j).comp
            (continuous_subtype_val.comp continuous_subtype_val)
        simpa only [ite_eq_right same] using coord
    have openCap : IsOpen cap := isOpen_lt continuous_const
       ((continuous_apply (A := fun _ : Corner => ℝ) p).comp continuous_subtype_val)
    have fixed : IsOpenMap (fun x : PositiveOctant => (position,x)) := by
      intro W openW
      have image : (fun x : PositiveOctant => (position,x)) '' W =
          ({position} : Set Face) ×ˢ W := by
        ext x
        obtain ⟨f,y⟩ := x
        constructor
        · rintro ⟨x,mem,arrival⟩
          have first : position = f := congrArg (fun a : BaseChartPoint => a.1) arrival
          have second : x = y := congrArg (fun a : BaseChartPoint => a.2) arrival
          exact ⟨first.symm,second ▸ mem⟩
        · rintro ⟨face,mem⟩
          exact ⟨y,mem,Prod.ext (Set.mem_singleton_iff.1 face).symm rfl⟩
      rw [image]
      exact (isOpen_discrete _).prod openW
    have continuousInsert : Continuous (fun q : HalfQuarterDisk => (i,q)) :=
      continuous_const.prodMk continuous_id
    apply (fixed.comp (openCap.isOpenEmbedding_subtypeVal.isOpenMap.comp
      (openSmall.isOpenEmbedding_subtypeVal.isOpenMap.comp h.isOpenMap))) _
    exact openU.preimage continuousInsert
  have union : baseQuarterChart v '' U =
      ⋃ i : Fin 6, (fun q : HalfQuarterDisk => baseQuarterChart v (i,q)) '' {q | (i,q) ∈ U} := by
    ext result
    constructor
    · rintro ⟨⟨i,q⟩,mem,rfl⟩
      exact mem_iUnion.2 ⟨i,q,mem,rfl⟩
    · intro mem
      obtain ⟨i,q,inU,rfl⟩ := mem_iUnion.1 mem
      exact ⟨(i,q),inU,rfl⟩
  rw [union]
  exact isOpen_iUnion localOpen

private noncomputable def baseRawAtlas (v : Vertex) : (Fin 6 × HalfQuarterDisk) ≃ₜ RawBaseCap v := by
  let raw := (RawBaseCap v).codRestrict (baseQuarterChart v) (fun q =>
    (base_cap_raw_image v _).2 ⟨q,rfl⟩)
  have onto : Function.Surjective raw := by
    rintro ⟨a,mem⟩
    obtain ⟨q,eq⟩ := (base_cap_raw_image v a).1 mem
    exact ⟨q,Subtype.ext eq⟩
  let e := Equiv.ofBijective raw
    ⟨fun _ _ eq => base_quarter_chart_injective v (congrArg Subtype.val eq),onto⟩
  exact e.toHomeomorphOfContinuousOpen (Continuous.subtype_mk (base_quarter_chart_continuous v) _)
    ((base_quarter_chart_open v).codRestrict (fun q => (base_cap_raw_image v _).2 ⟨q,rfl⟩))

private theorem base_glue_data {x y : BaseChartPoint} (h : BaseGlue x y) :
    ∃ (e : Edge) (low high : ℝ), x.1 = lowerFace e ∧ y.1 = upperFace e ∧
      x.2.val = edgeAxis (lowerCorners e) low high ∧
      y.2.val = edgeAxis (upperCorners e) low high := by
  cases h with
  | edge e x y a b hx hy => exact ⟨e,a,b,rfl,rfl,hx,hy⟩

private theorem base_arc_coordinates (ends : Bool → Corner) (x : PositiveOctant)
    (a b : ℝ) (arc : x.val = edgeAxis ends a b)
    (distinct : ends true ≠ ends false) (p : Equiv.Perm Corner) (side : Bool)
    (outgoing spare : Corner) (axes : spare ≠ 0 ∧ spare ≠ outgoing)
    (center : p 0 = ends side) (across : p outgoing = ends (!side)) :
    x.val (p spare) = 0 ∧ x.val (p outgoing) = (if side then a else b) := by
  have noCenter : p spare ≠ ends side := fun h => axes.1 (p.injective (h.trans center.symm))
  have noAcross : p spare ≠ ends (!side) := fun h => axes.2 (p.injective (h.trans across.symm))
  rw [arc,across]
  cases side
  · change p spare ≠ ends true at noAcross
    simp [edgeAxis,noCenter,noAcross,distinct]
  · change p spare ≠ ends false at noAcross
    simp [edgeAxis,noCenter,noAcross]

private theorem base_cap_gluing_is_cyclic (v : Vertex) (u w : Fin 6 × HalfQuarterDisk)
    (edge : BaseGlue (baseQuarterChart v u) (baseQuarterChart v w)) :
    BaseQuarterGlue u w ∨ BaseQuarterGlue w u := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := w
  obtain ⟨e,a,b,lowFace,highFace,lowArc,highArc⟩ := base_glue_data edge
  change (baseCorner (v,i)).1 = lowerFace e at lowFace
  change (baseCorner (v,j)).1 = upperFace e at highFace
  change (baseQuarterPoint v i x).val.val.val = edgeAxis (lowerCorners e) a b at lowArc
  change (baseQuarterPoint v j y).val.val.val = edgeAxis (upperCorners e) a b at highArc
  have onLink : edgeHasVertex e v := by
    let k := (baseCorner (v,i)).2
    have nonzero : (baseQuarterPoint v i x).val.val.val k ≠ 0 :=
      (baseQuarterPoint v i x).val.property.ne'
    have pointVertex : vertices (lowerFace e) k = v := by
      rw [← lowFace]
      exact base_corner_vertex v i
    by_cases atFirst : k = lowerCorners e false
    · exact ⟨false,atFirst ▸ pointVertex⟩
    · by_cases atLast : k = lowerCorners e true
      · exact ⟨true,atLast ▸ pointVertex⟩
      · exfalso
        apply nonzero
        rw [lowArc]
        simp [edgeAxis,atFirst,atLast]
  obtain ⟨slot,edgeAt⟩ := (link_is_hexagon.2.2.1 v e).1 onLink
  subst e
  let e := linkEdges v slot
  obtain ⟨side,forward | backward⟩ := link_boundary_endpoints v slot
  · have current : i = slot := (link_is_hexagon.1 v) (lowFace.trans forward.1.1.symm)
    have next : j = slot+1 := (link_is_hexagon.1 v) (highFace.trans forward.1.2.symm)
    subst i
    subst j
    have low := base_arc_coordinates (lowerCorners e) (baseQuarterPoint v slot x).val.val
      a b lowArc (edge_endpoints_distinct.1 e) (orientedLinkCoordinates v slot) side
      2 1 (by decide) forward.2.1 forward.2.2.1
    have high := base_arc_coordinates (upperCorners e) (baseQuarterPoint v (slot+1) y).val.val
      a b highArc (edge_endpoints_distinct.2 e) (orientedLinkCoordinates v (slot+1)) side
      1 2 (by decide) forward.2.2.2.1 forward.2.2.2.2
    have original := base_quarter_coordinates v slot x
    have successor := base_quarter_coordinates v (slot+1) y
    exact Or.inl (BaseQuarterGlue.consecutive slot x y (original.1.symm.trans low.1)
      (successor.2.symm.trans high.1)
      (original.2.symm.trans (low.2.trans (high.2.symm.trans successor.1))))
  · have current : j = slot := (link_is_hexagon.1 v) (highFace.trans backward.1.1.symm)
    have next : i = slot+1 := (link_is_hexagon.1 v) (lowFace.trans backward.1.2.symm)
    subst j
    subst i
    have high := base_arc_coordinates (upperCorners e) (baseQuarterPoint v slot y).val.val
      a b highArc (edge_endpoints_distinct.2 e) (orientedLinkCoordinates v slot) side
      2 1 (by decide) backward.2.1 backward.2.2.1
    have low := base_arc_coordinates (lowerCorners e) (baseQuarterPoint v (slot+1) x).val.val
      a b lowArc (edge_endpoints_distinct.1 e) (orientedLinkCoordinates v (slot+1)) side
      1 2 (by decide) backward.2.2.2.1 backward.2.2.2.2
    have original := base_quarter_coordinates v slot y
    have successor := base_quarter_coordinates v (slot+1) x
    exact Or.inr (BaseQuarterGlue.consecutive slot y x (original.1.symm.trans high.1)
      (successor.2.symm.trans low.1)
      (original.2.symm.trans (high.2.trans (low.2.symm.trans successor.1))))

private theorem base_atlas_forward (v : Vertex) (q : Fin 6 × HalfQuarterDisk) :
    (baseRawAtlas v q).val = baseQuarterChart v q := rfl

private theorem base_atlas_respects_raw_edge (v : Vertex) (x y : RawBaseCap v)
    (rel : BaseGlue x.val y.val) :
    Quot.mk BaseQuarterGlue ((baseRawAtlas v).symm x) =
      Quot.mk BaseQuarterGlue ((baseRawAtlas v).symm y) := by
  let h := baseRawAtlas v
  have left : baseQuarterChart v (h.symm x) = x.val := by
    rw [← base_atlas_forward,Homeomorph.apply_symm_apply]
  have right : baseQuarterChart v (h.symm y) = y.val := by
    rw [← base_atlas_forward,Homeomorph.apply_symm_apply]
  rw [← left,← right] at rel
  rcases base_cap_gluing_is_cyclic v _ _ rel with forward | backward
  · exact Quot.sound forward
  · exact (Quot.sound backward).symm

private theorem base_atlas_respects_quotient (v : Vertex) {x y : BaseChartPoint}
    (h : Relation.EqvGen BaseGlue x y) :
    ∀ (atX : x ∈ RawBaseCap v) (atY : y ∈ RawBaseCap v),
      Quot.mk BaseQuarterGlue ((baseRawAtlas v).symm ⟨x,atX⟩) =
        Quot.mk BaseQuarterGlue ((baseRawAtlas v).symm ⟨y,atY⟩) := by
  induction h with
  | rel a b edge =>
    intro atX atY
    exact base_atlas_respects_raw_edge v ⟨a,atX⟩ ⟨b,atY⟩ edge
  | refl a =>
    intros
    rfl
  | symm a b _ recurse =>
    intro atY atX
    exact (recurse atX atY).symm
  | trans a b c before _ first last =>
    intro atX atY
    have member : b ∈ RawBaseCap v := by
      change Quot.mk BaseGlue b ∈ baseCap v
      rw [← Quot.eqvGen_sound before]
      exact atX
    exact (first atX member).trans (last member atY)

private theorem base_quarter_map_member (v : Vertex) (p : Quot BaseQuarterGlue) :
    baseQuarterMap v p ∈ baseCap v := by
  induction p using Quot.inductionOn with
  | _ p =>
    exact (base_cap_raw_image v _).2 ⟨p,rfl⟩

private noncomputable def baseCapModel (v : Vertex) : Quot BaseQuarterGlue → baseCap v :=
  fun p => ⟨baseQuarterMap v p,base_quarter_map_member v p⟩

private theorem base_cap_model_bijective (v : Vertex) : Function.Bijective (baseCapModel v) := by
  constructor
  · intro x y same
    induction x using Quot.inductionOn with | _ x =>
    induction y using Quot.inductionOn with | _ y =>
    have sameRaw : Quot.mk BaseGlue (baseQuarterChart v x) =
        Quot.mk BaseGlue (baseQuarterChart v y) := congrArg Subtype.val same
    have connection := base_atlas_respects_quotient v (Quot.eqvGen_exact sameRaw)
      (baseRawAtlas v x).property (baseRawAtlas v y).property
    change Quot.mk BaseQuarterGlue ((baseRawAtlas v).symm (baseRawAtlas v x)) =
      Quot.mk BaseQuarterGlue ((baseRawAtlas v).symm (baseRawAtlas v y)) at connection
    simpa only [Homeomorph.symm_apply_apply] using connection
  · rintro ⟨x,within⟩
    induction x using Quot.inductionOn with
    | _ raw =>
      obtain ⟨q,eq⟩ := (base_cap_raw_image v raw).1 within
      refine ⟨Quot.mk BaseQuarterGlue q,Subtype.ext ?_⟩
      exact congrArg (Quot.mk BaseGlue) eq

private theorem base_cap_model_is_quotient (v : Vertex) :
    Topology.IsQuotientMap (baseCapModel v) := by
  let mapFromRaw := (baseCap v).restrictPreimage (Quot.mk BaseGlue)
  have stages : baseCapModel v ∘ Quot.mk BaseQuarterGlue = mapFromRaw ∘ baseRawAtlas v := rfl
  have collapse : Topology.IsQuotientMap mapFromRaw :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen (base_cap_open v)
  apply Topology.IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quot_mk
  rw [stages]
  exact collapse.comp (baseRawAtlas v).isQuotientMap

/-- The actual Klein-bottle open cap is homeomorphic to the cyclic gluing
of its six geometric quarter disks. -/
noncomputable def base_quarter_cap_homeomorphism (v : Vertex) :
    Quot BaseQuarterGlue ≃ₜ baseCap v := by
  let equiv := Equiv.ofBijective (baseCapModel v) (base_cap_model_bijective v)
  have quotient := base_cap_model_is_quotient v
  refine ⟨equiv,quotient.continuous,?_⟩
  apply quotient.continuous_iff.mpr
  convert continuous_id using 1
  funext x
  exact equiv.symm_apply_apply x

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
