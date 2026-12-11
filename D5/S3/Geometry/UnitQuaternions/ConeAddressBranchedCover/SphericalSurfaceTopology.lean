/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalSurfaceTopology
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The completed gluing is path connected and Hausdorff. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletedSurface
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCyclicLinks
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalVertexCaps
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Topology.Maps.Proper.Basic

/-! The completed gluing is path connected and Hausdorff. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
open Set
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (frame_faithful signedPerm zeroSigns)

private noncomputable def octantFromSimplex (x : Convexity.StdSimplex ℝ Corner) : PositiveOctant := by
  refine ⟨fun i => Real.sqrt (x.weights i),⟨?_,fun _ => Real.sqrt_nonneg _⟩⟩
  unfold isUnit
  simpa only [Real.sq_sqrt (x.weights_nonneg _)] using x.total_of_fintype

private theorem octant_from_simplex_continuous : Continuous octantFromSimplex := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact Real.continuous_sqrt.comp
    ((continuous_apply (A := fun _ : Corner => ℝ) i).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Corner).continuous)

private theorem octant_from_simplex_surjective : Function.Surjective octantFromSimplex := by
  intro x
  let w : Corner → ℝ := fun i => x.val i ^ 2
  have properties : w ∈ (⋂ i : Corner, {s | 0 ≤ s i}) ∩ {s | ∑ i, s i = 1} := by
    refine ⟨Set.mem_iInter.2 (fun i => ?_),x.property.1⟩
    change 0 ≤ x.val i ^ 2
    exact sq_nonneg _
  rw [← Convexity.StdSimplex.range_toFun_comp_weights (R := ℝ)] at properties
  obtain ⟨candidate,weights⟩ := properties
  refine ⟨candidate,Subtype.ext ?_⟩
  funext i
  change Real.sqrt (candidate.weights i) = x.val i
  have wi : candidate.weights i = x.val i ^ 2 := congrFun weights i
  rw [wi,Real.sqrt_sq (x.property.2 i)]

private theorem within_chart_joined (c : ReachableChart) (x y : PositiveOctant) :
    Joined (Quot.mk GluePoints ⟨c,x⟩) (Quot.mk GluePoints ⟨c,y⟩) := by
  obtain ⟨u,rfl⟩ := octant_from_simplex_surjective x
  obtain ⟨v,rfl⟩ := octant_from_simplex_surjective y
  let map (q : Convexity.StdSimplex ℝ Corner) : CompletedFrameSpace :=
    Quot.mk GluePoints ⟨c,octantFromSimplex q⟩
  have cont : Continuous map :=
    (continuous_quot_mk.comp (continuous_sigmaMk (i := c))).comp octant_from_simplex_continuous
  exact (PathConnectedSpace.joined u v).map cont

private def chartAnchor (c : ReachableChart) : CompletedFrameSpace :=
  Quot.mk GluePoints ⟨c,cornerUnit 0⟩

private theorem anchors_across_edge (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    Joined (chartAnchor (chartAt (lowerFace e) w))
      (chartAnchor (chartAt (upperFace e) (advance e w))) := by
  have a := within_chart_joined (chartAt (lowerFace e) w) (cornerUnit 0)
    (cornerUnit (lowerCorners e false))
  have b := within_chart_joined (chartAt (upperFace e) (advance e w))
    (cornerUnit (upperCorners e false)) (cornerUnit 0)
  have seam := corner_of_glued_edge_is_identified e false w
  exact a.trans (seam.symm ▸ b)

private theorem run_chart_one_step (c : ReachableChart) (e : Edge) (v : RawChart)
    (valid : runChart c.val e = some v) :
    ∃ d : ReachableChart, d.val = v ∧ Joined (chartAnchor c) (chartAnchor d) := by
  obtain ⟨⟨f,k⟩,phase⟩ := c
  let w : FrameAt (chartParity f) := ⟨k,phase⟩
  by_cases low : f = lowerFace e
  · subst f
    refine ⟨chartAt (upperFace e) (advance e w),?_,anchors_across_edge e w⟩
    exact Option.some.inj ((show runChart (lowerFace e,k) e = _ by simp [runChart,chartAt,advance,w]).symm.trans valid)
  · by_cases high : f = upperFace e
    · subst f
      refine ⟨chartAt (lowerFace e) (retreat e w),?_,?_⟩
      · exact Option.some.inj ((show runChart (upperFace e,k) e = _ by simp [runChart,chartAt,retreat,w,low]).symm.trans valid)
      · have bridge := (anchors_across_edge e (retreat e w)).symm
        rw [advance_retreat] at bridge
        exact bridge
    · simp [runChart,low,high] at valid

private theorem chart_anchor_along_path (path : List Edge) (c d : ReachableChart)
    (valid : runChartPath c.val path = some d.val) : Joined (chartAnchor c) (chartAnchor d) := by
  induction path generalizing c with
  | nil =>
    have same : c = d := Subtype.ext (Option.some.inj valid)
    rw [same]
  | cons e rest recurse =>
    simp only [runChartPath,List.foldl_cons,Option.bind_some] at valid
    cases stage : runChart c.val e with
    | none =>
      rw [stage] at valid
      have empty (trail : List Edge) :
          trail.foldl (fun state edge => state.bind (runChart · edge)) none = none := by
        induction trail with
        | nil => rfl
        | cons edge rest again => exact again
      rw [empty] at valid
      contradiction
    | some v =>
      obtain ⟨next,h,joined⟩ := run_chart_one_step c e v stage
      rw [stage,← h] at valid
      exact joined.trans (recurse next valid)

private def initialChart : ReachableChart :=
  chartAt 0 ⟨(Equiv.refl Corner,zeroSigns),by decide +kernel⟩

private theorem chart_reached_from_initial (c : ReachableChart) :
    ∃ path, runChartPath initialChart.val path = some c.val := by
  obtain ⟨path,acts⟩ := (face_charts_iff c.val.1 c.val.2.1 c.val.2.2).2 c.property
  have action (s : Signs) : (runChartPath initialChart.val path).map (applyFrame · s) =
      some (applyFrame c.val s) := by
    rw [chart_path_tracks]
    have start : applyFrame initialChart.val s = (0,s) := by
      change (0,signedPerm (Equiv.refl Corner) zeroSigns s) = (0,s)
      congr 1
      funext j
      change (s j ^^ false) = s j
      exact Bool.xor_false _
    rw [start]
    exact acts s
  obtain ⟨d,eval⟩ : ∃ d, runChartPath initialChart.val path = some d := by
    cases h : runChartPath initialChart.val path with
    | none => simp [h] at action
    | some d => exact ⟨d,rfl⟩
  have check (s : Signs) : applyFrame d s = applyFrame c.val s := by
    have reached := action s
    rw [eval] at reached
    exact Option.some.inj reached
  have same : d = c.val := by
    have faces : d.1 = c.val.1 := congrArg (fun point : Face × Signs => point.1) (check zeroSigns)
    apply Prod.ext faces
    change (d.2.1,d.2.2) = (c.val.2.1,c.val.2.2)
    have factors := frame_faithful d.2.1 c.val.2.1 d.2.2 c.val.2.2
      (fun v => congrArg (fun point : Face × Signs => point.2) (check (tetrahedron v)))
    exact Prod.ext factors.1 factors.2
  exact ⟨path,eval.trans (congrArg some same)⟩

/-- The actual filled spherical development is path connected. -/
theorem completed_spherical_development_path_connected : PathConnectedSpace CompletedFrameSpace := by
  let root := chartAnchor initialChart
  have reaches : ∀ x : CompletedFrameSpace, Joined root x := by
    intro x
    induction x using Quot.inductionOn with
    | _ x =>
      obtain ⟨c,y⟩ := x
      obtain ⟨p,found⟩ := chart_reached_from_initial c
      exact (chart_anchor_along_path p initialChart c found).trans
        (within_chart_joined c (cornerUnit 0) y)
  exact ⟨⟨root⟩,fun x y => (reaches x).symm.trans (reaches y)⟩

abbrev ClosedEdgeInterior (e : Edge) :=
  {x : PositiveOctant // x.val (transverse (lowerCorners e)) = 0}

def closedEdgeGraph (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : ClosedEdgeInterior e) : ChartPoint × ChartPoint :=
  (⟨chartAt (lowerFace e) w,x.val⟩,
    ⟨chartAt (upperFace e) (advance e w),renameOctant (lowerToUpper e) x.val⟩)

theorem closed_edge_graph_continuous (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    Continuous (closedEdgeGraph e w) := by
  have coordinate : Continuous (fun x : ClosedEdgeInterior e => x.val) := continuous_subtype_val
  have low := @continuous_sigmaMk ReachableChart (fun _ => PositiveOctant) _ (chartAt (lowerFace e) w)
  have high := @continuous_sigmaMk ReachableChart (fun _ => PositiveOctant) _
    (chartAt (upperFace e) (advance e w))
  exact (low.comp coordinate).prodMk
    (high.comp ((rename_octahedron_continuous (lowerToUpper e)).comp coordinate))

theorem graph_pair_is_glued (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (x : ClosedEdgeInterior e) : GluePoints (closedEdgeGraph e w x).1 (closedEdgeGraph e w x).2 := by
  let a := x.val.val (lowerCorners e false)
  let b := x.val.val (lowerCorners e true)
  have hx : x.val.val = edgeAxis (lowerCorners e) a b := by
    funext k
    rcases lower_endpoints_and_transverse e k with rfl | rfl | rfl
    · simp [edgeAxis,a]
    · simp [edgeAxis,b,(edge_endpoints_distinct.1 e)]
    · rw [x.property]
      simp [edgeAxis,(lower_transverse_off_ends e).1,(lower_transverse_off_ends e).2]
  have hy : (renameOctant (lowerToUpper e) x.val).val = edgeAxis (upperCorners e) a b := by
    funext k
    change x.val.val (lowerToUpper e k) = _
    rw [hx]
    exact upper_axis_reindexes e a b k
  exact GluePoints.edge e w.val.1 (lowerToUpper e) w.val.2 (reverses (upperCorners e))
    (lower_to_upper_frame e) w.property (advance e w).property x.val _ a b hx hy

theorem glued_pair_on_edge_graph {x y : ChartPoint} (glued : GluePoints x y) :
    ∃ (e : Edge) (w : FrameAt (chartParity (lowerFace e))) (p : ClosedEdgeInterior e),
      closedEdgeGraph e w p = (x,y) := by
  cases glued with
  | edge e p q t u step hl hu x y a b hx hy =>
    have act (v : Vertex) :
        signedPerm q u (tetrahedron v) =
          signedPerm (lowerToUpper e) (reverses (upperCorners e)) (tetrahedron v) :=
      congrArg Prod.snd (Option.some.inj ((step (tetrahedron v)).symm.trans
        (lower_to_upper_frame e (tetrahedron v))))
    obtain ⟨rfl,rfl⟩ := frame_faithful _ _ _ _ act
    let w : FrameAt (chartParity (lowerFace e)) := ⟨(p,t),hl⟩
    have zero : x.val (transverse (lowerCorners e)) = 0 := by
      rw [hx]
      simp [edgeAxis,(lower_transverse_off_ends e).1,(lower_transverse_off_ends e).2]
    refine ⟨e,w,⟨x,zero⟩,Prod.ext rfl ?_⟩
    have coordinates : (renameOctant (lowerToUpper e) x).val = y.val := by
      funext j
      change x.val (lowerToUpper e j) = y.val j
      rw [hx,hy]
      exact upper_axis_reindexes e a b j
    exact congrArg (Sigma.mk (chartAt (upperFace e) (advance e w))) (Subtype.ext coordinates)

private theorem raw_glue_graph_closed (h : CompactSpace PositiveOctant) :
    IsClosed ({p : ChartPoint × ChartPoint | GluePoints p.1 p.2} : Set (ChartPoint × ChartPoint)) := by
  let _ : CompactSpace PositiveOctant := h
  have same : {p : ChartPoint × ChartPoint | GluePoints p.1 p.2} =
      ⋃ e : Edge, ⋃ w : FrameAt (chartParity (lowerFace e)), range (closedEdgeGraph e w) := by
    ext p
    obtain ⟨x,y⟩ := p
    constructor
    · intro glued
      obtain ⟨e,w,t,equal⟩ := glued_pair_on_edge_graph glued
      exact mem_iUnion.2 ⟨e,mem_iUnion.2 ⟨w,t,equal⟩⟩
    · intro mem
      obtain ⟨e,within⟩ := mem_iUnion.1 mem
      obtain ⟨w,t,equal⟩ := mem_iUnion.1 within
      change GluePoints (x,y).1 (x,y).2
      rw [← equal]
      exact graph_pair_is_glued e w t
  rw [same]
  apply isClosed_iUnion_of_finite
  intro e
  apply isClosed_iUnion_of_finite
  intro w
  have base : IsClosed ({x : PositiveOctant | x.val (transverse (lowerCorners e)) = 0} :
      Set PositiveOctant) :=
    isClosed_eq ((continuous_apply (A := fun _ : Corner => ℝ) _).comp continuous_subtype_val)
      continuous_const
  let _ : CompactSpace (ClosedEdgeInterior e) := isCompact_iff_compactSpace.mp base.isCompact
  exact (isCompact_range (closed_edge_graph_continuous e w)).isClosed

private def chartCorners : Set ChartPoint :=
  range (fun ck : ReachableChart × Corner => (⟨ck.1,cornerUnit ck.2⟩ : ChartPoint))

private def cornerIdentifications : Set (ChartPoint × ChartPoint) :=
  {p | p.1 ∈ chartCorners ∧ p.2 ∈ chartCorners ∧ Quot.mk GluePoints p.1 = Quot.mk GluePoints p.2}

private theorem corner_identifications_closed : IsClosed cornerIdentifications := by
  have finite : chartCorners.Finite := finite_range _
  exact ((finite.prod finite).subset (fun p hp => ⟨hp.1,hp.2.1⟩)).isClosed

theorem lower_neighbor_is_open {a b : ChartPoint} {i : Corner}
    (inside : OpenSide b.2 i) (glued : GluePoints a b) :
    ∃ j : Corner, OpenSide a.2 j := by
  cases glued with
  | edge e p q t u step hl hu x y r s hx hy =>
    have vector : x.val = fun k => y.val ((lowerToUpper e).symm k) := by
      funext k
      rw [hx,hy]
      have reindexed := upper_axis_reindexes e r s ((lowerToUpper e).symm k)
      rwa [Equiv.apply_symm_apply] at reindexed
    refine ⟨lowerToUpper e i,?_⟩
    unfold OpenSide
    rw [vector]
    constructor
    · dsimp only
      rw [Equiv.symm_apply_apply]
      exact inside.1
    · intro j different
      apply inside.2
      intro same
      exact different ((lowerToUpper e).symm_apply_eq.mp same)

private theorem open_side_classification (a b : ChartPoint) (i : Corner) (inside : OpenSide a.2 i)
    (eq : Quot.mk GluePoints a = Quot.mk GluePoints b) :
    a = b ∨ GluePoints a b ∨ GluePoints b a := by
  cases grade : chartParity a.1.val.1
  · obtain ⟨neighbor,_,glued,classified⟩ := open_side_class_two_points a i grade inside
    rcases (classified b).1 eq.symm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl glued)
  · obtain ⟨low,_,glued⟩ := upper_open_side_has_neighbor a i grade inside
    obtain ⟨opposite,inLow⟩ := lower_neighbor_is_open inside glued
    obtain ⟨neighbor,_,step,classified⟩ :=
      open_side_class_two_points low opposite (glued_face_phases glued).1 inLow
    have same : neighbor = a :=
      lower_open_side_neighbor_unique (glued_face_phases glued).1 inLow step glued
    rw [same] at classified
    rcases (classified b).1 (eq.symm.trans (Quot.sound glued).symm) with rfl | rfl
    · exact Or.inr (Or.inr glued)
    · exact Or.inl rfl

private theorem closed_point_relation (h : CompactSpace PositiveOctant) :
    IsClosed ({p : ChartPoint × ChartPoint | Quot.mk GluePoints p.1 = Quot.mk GluePoints p.2} :
      Set (ChartPoint × ChartPoint)) := by
  let D : Set (ChartPoint × ChartPoint) := {p | p.1 = p.2}
  let G : Set (ChartPoint × ChartPoint) := {p | GluePoints p.1 p.2}
  let R : Set (ChartPoint × ChartPoint) := Prod.swap ⁻¹' G
  have classify :
      {p : ChartPoint × ChartPoint | Quot.mk GluePoints p.1 = Quot.mk GluePoints p.2} =
        ((D ∪ G) ∪ R) ∪ cornerIdentifications := by
    ext p
    obtain ⟨a,b⟩ := p
    constructor
    · intro eq
      change Quot.mk GluePoints a = Quot.mk GluePoints b at eq
      let target := inSphere a.1 a.2
      have bImage : inSphere b.1 b.2 = target := by
        exact congrArg completedDevelopment eq.symm
      by_cases someZero : ∃ i, target.val i = 0
      · obtain ⟨i,zero⟩ := someZero
        by_cases secondZero : ∃ j, j ≠ i ∧ target.val j = 0
        · obtain ⟨j,different,zeroJ⟩ := secondZero
          obtain ⟨axis,sign,value⟩ := two_zero_coordinates_force_axis target j i different zeroJ zero
          have atA := (axis_preimage_is_chart_corner a.1 a.2 axis sign value).1
          have atB := (axis_preimage_is_chart_corner b.1 b.2 axis sign (bImage.trans value)).1
          refine Or.inr ⟨?_,?_,eq⟩
          · exact ⟨(a.1,a.1.val.2.1.symm axis),Sigma.ext rfl (heq_of_eq atA.symm)⟩
          · exact ⟨(b.1,b.1.val.2.1.symm axis),Sigma.ext rfl (heq_of_eq atB.symm)⟩
        · have regular : ∀ j, j ≠ i → target.val j ≠ 0 := fun j different h => secondZero ⟨j,different,h⟩
          have inSide : OpenSide a.2 (a.1.val.2.1.symm i) :=
            target_open_side_in_chart a target rfl i zero regular
          rcases open_side_classification a b _ inSide eq with same | edge | reverse
          · exact Or.inl (Or.inl (Or.inl same))
          · exact Or.inl (Or.inl (Or.inr edge))
          · exact Or.inl (Or.inr reverse)
      · have interior : ChartInterior a := target_interior_chart_interior a
          (fun i hz => someZero ⟨i,hz⟩)
        exact Or.inl (Or.inl (Or.inl (interior_chart_point_injective a b interior eq)))
    · rintro (((same | edge) | reverse) | corner)
      · exact congrArg (Quot.mk GluePoints) same
      · exact Quot.sound edge
      · exact (Quot.sound reverse).symm
      · exact corner.2.2
  rw [classify]
  have diagonal : IsClosed D := isClosed_eq continuous_fst continuous_snd
  have edges : IsClosed G := raw_glue_graph_closed h
  exact ((diagonal.union edges).union (edges.preimage continuous_swap)).union corner_identifications_closed

private theorem completed_quotient_map_closed (h : CompactSpace PositiveOctant) :
    IsClosedMap (Quot.mk GluePoints) := by
  let _ : CompactSpace PositiveOctant := h
  intro C closed
  rw [← isQuotientMap_quot_mk.isClosed_preimage]
  let E : Set (ChartPoint × ChartPoint) :=
    {p | Quot.mk GluePoints p.1 = Quot.mk GluePoints p.2}
  have saturated : (Quot.mk GluePoints) ⁻¹' ((Quot.mk GluePoints) '' C) =
      Prod.fst '' (E ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨y,hy,eq⟩
      exact ⟨(x,y),⟨eq.symm,hy⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨eq,mem⟩,rfl⟩
      exact ⟨v,mem,eq.symm⟩
  rw [saturated]
  exact isClosedMap_fst_of_compactSpace _ ((closed_point_relation h).inter (closed.preimage continuous_snd))

/-- The actual closed spherical gluing is Hausdorff. -/
theorem completed_development_hausdorff (h : CompactSpace PositiveOctant) : T2Space CompletedFrameSpace := by
  let _ : CompactSpace PositiveOctant := h
  let projection := Quot.mk GluePoints
  let closed := completed_quotient_map_closed h
  let relation : Set (ChartPoint × ChartPoint) :=
    {p | projection p.1 = projection p.2}
  have closedRel : IsClosed relation := closed_point_relation h
  have closedFiber (x : CompletedFrameSpace) : IsClosed (projection ⁻¹' {x}) := by
    obtain ⟨a,rfl⟩ := (Quot.exists_rep x)
    exact closedRel.preimage (continuous_id.prodMk continuous_const)
  refine (t2Space_iff CompletedFrameSpace).mpr fun x y different => ?_
  let A := projection ⁻¹' {x}
  let B := projection ⁻¹' {y}
  have disjoint : Disjoint A B := by
    apply disjoint_left.2
    intro a atX atY
    have hx : projection a = x := atX
    have hy : projection a = y := atY
    exact different (hx.symm.trans hy)
  obtain ⟨U,V,Uopen,Vopen,inU,inV,sep⟩ :=
    (SeparatedNhds.of_isCompact_isCompact (closedFiber x).isCompact (closedFiber y).isCompact disjoint)
  refine ⟨(projection '' Uᶜ)ᶜ,(projection '' Vᶜ)ᶜ,
    (closed _ Uopen.isClosed_compl).isOpen_compl,(closed _ Vopen.isClosed_compl).isOpen_compl,
    ?_,?_,?_⟩
  · rintro ⟨a,outside,eq⟩
    exact outside (inU eq)
  · rintro ⟨a,outside,eq⟩
    exact outside (inV eq)
  · apply disjoint_left.2
    intro point left right
    obtain ⟨a,rfl⟩ := Quot.exists_rep point
    have inLeft : a ∈ U := by
      by_contra out
      exact left ⟨a,out,rfl⟩
    have inRight : a ∈ V := by
      by_contra out
      exact right ⟨a,out,rfl⟩
    exact disjoint_left.1 sep inLeft inRight

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
