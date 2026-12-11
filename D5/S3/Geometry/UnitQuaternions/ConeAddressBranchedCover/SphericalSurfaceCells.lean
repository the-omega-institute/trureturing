/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalSurfaceCells
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed octant and edge cells and their open strata in the completed surface. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingCover

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set
open Set Topology

def faceCell (f : ReachableChart) (x : PositiveOctant) : CompletedFrameSpace :=
  Quot.mk GluePoints ⟨f,x⟩

private theorem face_cell_continuous (f : ReachableChart) : Continuous (faceCell f) :=
  continuous_quot_mk.comp (@continuous_sigmaMk ReachableChart (fun _ => PositiveOctant) _ f)

private theorem face_cell_injective (f : ReachableChart) : Function.Injective (faceCell f) := by
  intro x y same
  have projected : inSphere f x = inSphere f y := congrArg completedDevelopment same
  exact chart_coordinate_injective f projected

theorem face_cell_closed_embedding (f : ReachableChart) : IsClosedEmbedding (faceCell f) := by
  let _ : T2Space CompletedFrameSpace := completed_development_hausdorff positive_octant_compact
  let _ : CompactSpace PositiveOctant := positive_octant_compact
  exact (face_cell_continuous f).isClosedEmbedding (face_cell_injective f)

theorem open_face_cells_disjoint :
    (univ : Set ReachableChart).PairwiseDisjoint interiorOfChart := by
  intro f _ g _ different
  apply disjoint_left.2
  rintro q ⟨x,interiorX,sameX⟩ ⟨y,_interiorY,sameY⟩
  have eq := interior_chart_point_injective (⟨f,x⟩ : ChartPoint) ⟨g,y⟩
    (fun k => (interiorX k).ne') (sameX.trans sameY.symm)
  exact different (congrArg Sigma.fst eq)

theorem closed_face_cells_cover : ⋃ f : ReachableChart, range (faceCell f) = univ := by
  apply eq_univ_of_forall
  intro q
  induction q using Quot.inductionOn with
  | _ a => exact mem_iUnion.2 ⟨a.1,a.2,rfl⟩

def edgeCell (e : Edge) (w : FrameAt (chartParity (lowerFace e)))
    (p : ClosedEdgeInterior e) : CompletedFrameSpace :=
  Quot.mk GluePoints (closedEdgeGraph e w p).1

private theorem edge_cell_continuous (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    Continuous (edgeCell e w) :=
  continuous_quot_mk.comp (continuous_fst.comp (closed_edge_graph_continuous e w))

theorem edge_cell_closed_embedding (e : Edge) (w : FrameAt (chartParity (lowerFace e))) :
    IsClosedEmbedding (edgeCell e w) := by
  let _ : T2Space CompletedFrameSpace := completed_development_hausdorff positive_octant_compact
  let _ : CompactSpace PositiveOctant := positive_octant_compact
  have closed : IsClosed ({p : PositiveOctant | p.val (transverse (lowerCorners e)) = 0} :
      Set PositiveOctant) :=
    isClosed_eq ((continuous_apply (A := fun _ : Corner => ℝ) _).comp continuous_subtype_val)
      continuous_const
  let _ : CompactSpace (ClosedEdgeInterior e) := isCompact_iff_compactSpace.mp closed.isCompact
  apply (edge_cell_continuous e w).isClosedEmbedding
  intro x y same
  apply Subtype.ext
  exact face_cell_injective (chartAt (lowerFace e) w) same

abbrev VertexCellIndex := Σ a : Corner × Bool, AxisRepresentatives a.1 a.2

def vertexCell (a : VertexCellIndex) : CompletedFrameSpace :=
  (axisRepresentativePoint a.1.1 a.1.2 a.2).val

theorem vertex_cell_cardinality : Fintype.card VertexCellIndex = 48 := by
  have count (a : Corner × Bool) : Fintype.card (AxisRepresentatives a.1 a.2) = 8 :=
    actual_axis_link_class_count a
  rw [Fintype.card_sigma]
  simp [count,Corner]

def developedVertices : Set CompletedFrameSpace :=
  {q | ∃ ax : Corner × Bool, completedDevelopment q = signedUnit ax.1 ax.2}

theorem vertex_cell_injective : Function.Injective vertexCell := by
  rintro ⟨a,x⟩ ⟨b,y⟩ same
  have relation : (axisRepresentativePoint a.1 a.2 x).val =
      (axisRepresentativePoint b.1 b.2 y).val := same
  have images := congrArg completedDevelopment relation
  have atA := (axisRepresentativePoint a.1 a.2 x).property
  have atB := (axisRepresentativePoint b.1 b.2 y).property
  have sig : a = b := signed_axis_points_injective (atA.symm.trans (images.trans atB))
  subst b
  have equal := (axisRepresentative_bijective a.1 a.2).1 (Subtype.ext relation)
  exact congrArg (Sigma.mk a) equal

theorem vertex_cell_range : range vertexCell = developedVertices := by
  ext x
  constructor
  · rintro ⟨⟨a,w⟩,rfl⟩
    exact ⟨a,(axisRepresentativePoint a.1 a.2 w).property⟩
  · rintro ⟨a,h⟩
    obtain ⟨t,atT⟩ := (axisRepresentative_bijective a.1 a.2).2 ⟨x,h⟩
    exact ⟨⟨a,t⟩,congrArg Subtype.val atT⟩

theorem lower_coordinates_sq_sum (e : Edge) (x : ClosedEdgeInterior e) :
    x.val.val (lowerCorners e false)^2 + x.val.val (lowerCorners e true)^2 = 1 := by
  have eq := x.val.property.1
  unfold isUnit at eq
  have order : ∀ e : Edge, Function.Bijective
      (fun i : Fin 3 => ![lowerCorners e false,lowerCorners e true,transverse (lowerCorners e)] i) := by
    decide +kernel
  let rename := Equiv.ofBijective _ (order e)
  have radius := (Equiv.sum_comp rename (fun k => x.val.val k ^ 2)).trans eq
  rw [Fin.sum_univ_three] at radius
  change x.val.val (lowerCorners e false)^2 + x.val.val (lowerCorners e true)^2 +
    x.val.val (transverse (lowerCorners e))^2 = 1 at radius
  simpa only [x.property,zero_pow (by decide : 2 ≠ 0),add_zero] using radius

private def edgeSquaring (e : Edge) (x : ClosedEdgeInterior e) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.val.val (lowerCorners e true)^2, sq_nonneg _,by
    linarith [lower_coordinates_sq_sum e x,sq_nonneg (x.val.val (lowerCorners e false))]⟩

private noncomputable def edgeFromInterval (e : Edge) (t : Set.Icc (0 : ℝ) 1) : ClosedEdgeInterior e := by
  let a := Real.sqrt (1-t.val)
  let b := Real.sqrt t.val
  let x := edgeAxis (lowerCorners e) a b
  have coord0 : x (lowerCorners e false) = a := by
    simp [x,edgeAxis]
  have coord1 : x (lowerCorners e true) = b := by
    simp [x,edgeAxis,(edge_endpoints_distinct.1 e)]
  have coord2 : x (transverse (lowerCorners e)) = 0 := by
    simp [x,edgeAxis,(lower_transverse_off_ends e).1,(lower_transverse_off_ends e).2]
  have order : ∀ e : Edge, Function.Bijective
      (fun i : Fin 3 => ![lowerCorners e false,lowerCorners e true,transverse (lowerCorners e)] i) := by
    decide +kernel
  let rename := Equiv.ofBijective _ (order e)
  have unit : isUnit x := by
    unfold isUnit
    rw [← Equiv.sum_comp rename,Fin.sum_univ_three]
    change x (lowerCorners e false)^2 + x (lowerCorners e true)^2 +
      x (transverse (lowerCorners e))^2 = 1
    rw [coord0,coord1,coord2]
    simp [a,b,Real.sq_sqrt (sub_nonneg.mpr t.property.2),Real.sq_sqrt t.property.1]
  exact ⟨⟨x,unit,fun k => by
    rcases lower_endpoints_and_transverse e k with rfl | rfl | rfl
    · rw [coord0]
      exact Real.sqrt_nonneg _
    · rw [coord1]
      exact Real.sqrt_nonneg _
    · rw [coord2]⟩,coord2⟩

/-- Each closed edge arc is parametrized by the square of its second
endpoint coordinate, giving the actual closed unit interval. -/
noncomputable def closed_edge_interval (e : Edge) : ClosedEdgeInterior e ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun := edgeSquaring e
  invFun := edgeFromInterval e
  left_inv x := by
    let lo := x.val.val (lowerCorners e false)
    let hi := x.val.val (lowerCorners e true)
    have radius : 1 - hi^2 = lo^2 := by linarith [lower_coordinates_sq_sum e x]
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change edgeAxis (lowerCorners e) (Real.sqrt (1-hi^2)) (Real.sqrt (hi^2)) k = x.val.val k
    rw [radius,Real.sqrt_sq (x.val.property.2 _),Real.sqrt_sq (x.val.property.2 _)]
    rcases lower_endpoints_and_transverse e k with rfl | rfl | rfl
    · simp [edgeAxis]
    · simp [edgeAxis,(edge_endpoints_distinct.1 e)]
    · simp [edgeAxis,x.property,(lower_transverse_off_ends e).1,(lower_transverse_off_ends e).2]
  right_inv t := by
    apply Subtype.ext
    change (edgeAxis (lowerCorners e) (Real.sqrt (1-t.val)) (Real.sqrt t.val)
      (lowerCorners e true))^2 = t.val
    simp [edgeAxis,(edge_endpoints_distinct.1 e),Real.sq_sqrt t.property.1]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : Continuous (fun x : ClosedEdgeInterior e => x.val.val (lowerCorners e true)) :=
      (continuous_apply (A := fun _ : Corner => ℝ) _).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact h.pow 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    change Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
      edgeAxis (lowerCorners e) (Real.sqrt (1-t.val)) (Real.sqrt t.val) k)
    unfold edgeAxis
    split
    · exact Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)
    · split
      · exact Real.continuous_sqrt.comp continuous_subtype_val
      · exact continuous_const

theorem interval_interior_is_open_side (e : Edge) (t : Set.Icc (0 : ℝ) 1)
    (inside : 0 < t.val ∧ t.val < 1) :
    OpenSide ((closed_edge_interval e).symm t).val (transverse (lowerCorners e)) := by
  refine ⟨((closed_edge_interval e).symm t).property,?_⟩
  intro k ne
  change edgeAxis (lowerCorners e) (Real.sqrt (1-t.val)) (Real.sqrt t.val) k ≠ 0
  rcases lower_endpoints_and_transverse e k with rfl | rfl | rfl
  · simpa [edgeAxis] using (Real.sqrt_pos.2 (sub_pos.2 inside.2)).ne'
  · simpa [edgeAxis,(edge_endpoints_distinct.1 e)] using (Real.sqrt_pos.2 inside.1).ne'
  · exact (ne rfl).elim

def regularEdges : Set CompletedFrameSpace :=
  {p | ∃ k : Corner, (completedDevelopment p).val k = 0 ∧
      ∀ j, j ≠ k → (completedDevelopment p).val j ≠ 0}

def openEdgeCell (e : LiftedEdges) : Set CompletedFrameSpace :=
  edgeCell e.1 e.2 '' {q | OpenSide q.val (transverse (lowerCorners e.1))}

private theorem low_edge_of_chart_coordinate_unique :
    ∀ e d : Edge, lowerFace e = lowerFace d →
      transverse (lowerCorners e) = transverse (lowerCorners d) → e = d := by
  decide +kernel

private theorem open_edge_same_label (e d : LiftedEdges) (x : ClosedEdgeInterior e.1)
    (y : ClosedEdgeInterior d.1) (insideX : OpenSide x.val (transverse (lowerCorners e.1)))
    (insideY : OpenSide y.val (transverse (lowerCorners d.1)))
    (h : edgeCell e.1 e.2 x = edgeCell d.1 d.2 y) : e = d := by
  let a := (closedEdgeGraph e.1 e.2 x).1
  let b := (closedEdgeGraph d.1 d.2 y).1
  have lowerA : chartParity a.1.val.1 = false := lower_phase e.1
  have lowerB : chartParity b.1.val.1 = false := lower_phase d.1
  have ax : OpenSide a.2 (transverse (lowerCorners e.1)) := insideX
  obtain ⟨c,_,glue,classification⟩ := open_side_class_two_points a _ lowerA ax
  have equality : Quot.mk GluePoints b = Quot.mk GluePoints a := h.symm
  have raw : a = b := by
    rcases (classification b).1 equality with same | high
    · exact same.symm
    · have contradiction := (glued_face_phases glue).2
      rw [← high,lowerB] at contradiction
      cases contradiction
  have charts : a.1 = b.1 := congrArg Sigma.fst raw
  have values : a.2 = b.2 := congrArg (fun p : ChartPoint => p.2) raw
  have sameFace : lowerFace e.1 = lowerFace d.1 :=
    congrArg (fun z : ReachableChart => z.val.1) charts
  have sameAxis : transverse (lowerCorners e.1) = transverse (lowerCorners d.1) := by
    by_contra different
    have zero : a.2.val (transverse (lowerCorners e.1)) = 0 := insideX.1
    apply insideY.2 _ different
    change b.2.val (transverse (lowerCorners e.1)) = 0
    rw [← values]
    exact zero
  have sameEdge := low_edge_of_chart_coordinate_unique _ _ sameFace sameAxis
  obtain ⟨i,u⟩ := e
  obtain ⟨j,v⟩ := d
  change i = j at sameEdge
  subst j
  apply congrArg (Sigma.mk i)
  apply Subtype.ext
  exact congrArg (fun c : ReachableChart => c.val.2) charts

theorem open_edge_cells_disjoint :
    (univ : Set LiftedEdges).PairwiseDisjoint openEdgeCell := by
  intro e _ d _ different
  apply disjoint_left.2
  rintro p ⟨x,insideX,sameX⟩ ⟨y,insideY,sameY⟩
  exact different (open_edge_same_label e d x y insideX insideY (sameX.trans sameY.symm))

private theorem open_side_maps_to_regular_edge (a : ChartPoint) (k : Corner)
    (onSide : OpenSide a.2 k) : Quot.mk GluePoints a ∈ regularEdges := by
  let p := a.1.val.2.1
  let t := a.1.val.2.2
  have formula (l : Corner) :
      (completedDevelopment (Quot.mk GluePoints a)).val (p l) =
      signValue (t l) * a.2.val l := by
    change signValue (t (p.symm (p l))) * a.2.val (p.symm (p l)) = _
    rw [p.symm_apply_apply]
  have nonzeroSign (l : Corner) : signValue (t l) ≠ 0 := by
    unfold signValue
    split <;> norm_num
  refine ⟨p k,by rw [formula,onSide.1,mul_zero],?_⟩
  intro l different
  obtain ⟨j,rfl⟩ := p.surjective l
  rw [formula]
  exact mul_ne_zero (nonzeroSign j) (onSide.2 j (fun eq => different (congrArg p eq)))

private theorem lower_open_edge_belongs_to_cell (a b : ChartPoint) (k : Corner)
    (onSide : OpenSide a.2 k) (glue : GluePoints a b) :
    ∃ e : LiftedEdges, Quot.mk GluePoints a ∈ openEdgeCell e := by
  obtain ⟨e,w,p,equal⟩ := glued_pair_on_edge_graph glue
  have left : (closedEdgeGraph e w p).1 = a := congrArg Prod.fst equal
  have angle : OpenSide p.val k := by
    rw [← left] at onSide
    exact onSide
  have direction : transverse (lowerCorners e) = k := by
    by_contra different
    exact angle.2 _ different p.property
  refine ⟨⟨e,w⟩,p,?_ ,congrArg (Quot.mk GluePoints) left⟩
  let point : PositiveOctant := p.val
  change OpenSide point (transverse (lowerCorners e))
  have inside : OpenSide point k := angle
  exact direction.symm ▸ inside

/-- The open edge arcs of the genuine quotient form its entire regular
one-dimensional stratum, and the indexed arcs have disjoint interiors. -/
theorem spherical_edge_cell_partition :
    (⋃ e : LiftedEdges, openEdgeCell e) = regularEdges ∧
      (univ : Set LiftedEdges).PairwiseDisjoint openEdgeCell := by
  refine ⟨?_,open_edge_cells_disjoint⟩
  ext point
  constructor
  · intro mem
    obtain ⟨⟨e,w⟩,p,inside,rfl⟩ := mem_iUnion.1 mem
    exact open_side_maps_to_regular_edge (closedEdgeGraph e w p).1 _ inside
  · intro member
    induction point using Quot.inductionOn with
    | _ a =>
      obtain ⟨z,zero,others⟩ := member
      have inside := target_open_side_in_chart a (inSphere a.1 a.2) rfl z zero others
      cases grade : chartParity a.1.val.1
      · obtain ⟨b,_,glue⟩ := lower_open_side_has_neighbor a _ grade inside
        exact mem_iUnion.2 (lower_open_edge_belongs_to_cell a b _ inside glue)
      · obtain ⟨b,_,glue⟩ := upper_open_side_has_neighbor a _ grade inside
        obtain ⟨j,onSide⟩ := lower_neighbor_is_open inside glue
        obtain ⟨label,poss⟩ := lower_open_edge_belongs_to_cell b a j onSide glue
        exact mem_iUnion.2 ⟨label,Quot.sound glue ▸ poss⟩

def developedOpenFaces : Set CompletedFrameSpace :=
  {x | ∀ k : Corner, (completedDevelopment x).val k ≠ 0}

private theorem face_interior_develops_nonzero (f : ReachableChart) (x : PositiveOctant)
    (inside : x ∈ openOctantPoints) : ∀ k, (inSphere f x).val k ≠ 0 := by
  intro k
  let i := f.val.2.1.symm k
  change signValue (f.val.2.2 i) * x.val i ≠ 0
  have nonzero : signValue (f.val.2.2 i) ≠ 0 := by
    unfold signValue
    split <;> norm_num
  exact mul_ne_zero nonzero (inside i).ne'

theorem open_faces_cover_face_stratum :
    (⋃ f : ReachableChart, interiorOfChart f) = developedOpenFaces := by
  ext p
  constructor
  · intro inside
    obtain ⟨f,x,hx,rfl⟩ := mem_iUnion.1 inside
    exact face_interior_develops_nonzero f x hx
  · intro regular
    induction p using Quot.inductionOn with
    | _ a =>
      have raw := target_interior_chart_interior a regular
      have positive : a.2 ∈ openOctantPoints :=
        fun j => lt_of_le_of_ne (a.2.property.2 j) (raw j).symm
      exact mem_iUnion.2 ⟨a.1,a.2,positive,rfl⟩

theorem face_edge_disjoint : Disjoint developedOpenFaces regularEdges := by
  apply disjoint_left.2
  rintro p interior ⟨i,zero,_⟩
  exact interior i zero

private theorem axes_off_coordinate (a b : Corner) (different : b ≠ a) (sign : Bool) :
    (signedUnit a sign).val b = 0 := by
  change (if b = a then signValue sign else 0) = 0
  rw [ite_eq_right different]

theorem face_vertex_disjoint : Disjoint developedOpenFaces developedVertices := by
  apply disjoint_left.2
  rintro p inside ⟨⟨a,sign⟩,atAxis⟩
  have next_diff : ∀ c : Corner, c+1 ≠ c := by decide +kernel
  have different := next_diff a
  exact inside (a+1) (atAxis.symm ▸ axes_off_coordinate a (a+1) different sign)

theorem edge_vertex_disjoint : Disjoint regularEdges developedVertices := by
  apply disjoint_left.2
  rintro p ⟨i,_,remaining⟩ ⟨⟨a,sign⟩,atAxis⟩
  have slot : ∀ (i a : Corner), ∃ j, j ≠ i ∧ j ≠ a := by
    decide +kernel
  obtain ⟨j,fromI,fromAxis⟩ := slot i a
  exact remaining j fromI (atAxis.symm ▸ axes_off_coordinate a j fromAxis sign)

theorem cells_exhaust_completed_space :
    (developedOpenFaces ∪ regularEdges) ∪ developedVertices = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases zero : ∃ i, (completedDevelopment p).val i = 0
  · obtain ⟨i,eq⟩ := zero
    by_cases second : ∃ j, j ≠ i ∧ (completedDevelopment p).val j = 0
    · obtain ⟨j,diff,eqJ⟩ := second
      obtain ⟨axis,sign,h⟩ := two_zero_coordinates_force_axis (completedDevelopment p) j i diff eqJ eq
      exact Or.inr ⟨(axis,sign),h⟩
    · exact Or.inl (Or.inr ⟨i,eq,fun j diff eqJ => second ⟨j,diff,eqJ⟩⟩)
  · exact Or.inl (Or.inl (fun k vanishes => zero ⟨k,vanishes⟩))

def face_index_equivalence : ReachableChart ≃ LiftedFaces where
  toFun x := ⟨x.val.1,⟨x.val.2,x.property⟩⟩
  invFun x := ⟨(x.1,x.2.val),x.2.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
