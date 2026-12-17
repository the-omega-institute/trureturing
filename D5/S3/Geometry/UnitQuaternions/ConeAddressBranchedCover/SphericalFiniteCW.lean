/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalFiniteCW
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual cell attachments give a finite two-dimensional CW structure. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalActualSurfaceAtlas
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalSurfaceCells
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.CWComplex.Classical.Finite

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open Set Metric Topology

private abbrev SquarePlane := Fin 2 → ℝ

private def coordinate (i : Fin 2) : SquarePlane →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private def coordinateSum : SquarePlane →L[ℝ] ℝ := coordinate 0 + coordinate 1

private def triangle : Set SquarePlane :=
  (coordinate 0 ⁻¹' Ici 0 ∩ coordinate 1 ⁻¹' Ici 0) ∩ coordinateSum ⁻¹' Iic 1

private theorem triangle_mem (p : SquarePlane) :
    p ∈ triangle ↔ (0 ≤ p 0 ∧ 0 ≤ p 1) ∧ p 0 + p 1 ≤ 1 := Iff.rfl

private theorem triangle_convex : Convex ℝ triangle :=
  (((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage (coordinate 0).toLinearMap).inter
    ((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage (coordinate 1).toLinearMap)).inter
      ((convex_Iic (𝕜 := ℝ) (1 : ℝ)).linear_preimage coordinateSum.toLinearMap)

private theorem triangle_closed : IsClosed triangle :=
  ((isClosed_Ici.preimage (coordinate 0).continuous).inter
    (isClosed_Ici.preimage (coordinate 1).continuous)).inter
      (isClosed_Iic.preimage coordinateSum.continuous)

private theorem triangle_bounded : Bornology.IsBounded triangle := by
  refine (isCompact_Icc (a := (0 : SquarePlane)) (b := 1)).isBounded.subset ?_
  intro x hx
  obtain ⟨⟨x0,x1⟩,bound⟩ := (triangle_mem x).1 hx
  change (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1)
  constructor
  · intro i
    fin_cases i
    · exact x0
    · exact x1
  · intro i
    fin_cases i
    · change x 0 ≤ 1
      linarith
    · change x 1 ≤ 1
      linarith

private theorem triangle_interior (p : SquarePlane) :
    p ∈ interior triangle ↔ (0 < p 0 ∧ 0 < p 1) ∧ p 0 + p 1 < 1 := by
  have coordinate_surj (i : Fin 2) : Function.Surjective (coordinate i) := fun r => ⟨fun _ => r,rfl⟩
  have sum_surj : Function.Surjective coordinateSum := by
    intro r
    refine ⟨![r,0],?_⟩
    change r + 0 = r
    exact add_zero _
  unfold triangle
  rw [interior_inter,interior_inter,(coordinate 0).interior_preimage (coordinate_surj 0),
    (coordinate 1).interior_preimage (coordinate_surj 1),coordinateSum.interior_preimage sum_surj,
    interior_Ici,interior_Iic]
  rfl

private theorem octant_sum (p : PositiveOctant) :
    p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 := by
  have sum : (∑ i : Corner, p.val i ^ 2) = 1 := p.property.1
  rwa [Fin.sum_univ_three] at sum

private def to_triangle (p : PositiveOctant) : triangle :=
  ⟨![p.val 0 ^ 2,p.val 1 ^ 2],(triangle_mem _).2
    ⟨⟨sq_nonneg _,sq_nonneg _⟩,by
      change p.val 0 ^ 2 + p.val 1 ^ 2 ≤ 1
      linarith [octant_sum p,sq_nonneg (p.val 2)]⟩⟩

private noncomputable def from_triangle (p : triangle) : PositiveOctant := by
  have ⟨⟨x0,x1⟩,bound⟩ := (triangle_mem p.val).1 p.property
  let z : ℝ := 1 - (p.val 0 + p.val 1)
  have z0 : 0 ≤ z := sub_nonneg.mpr bound
  refine ⟨![Real.sqrt (p.val 0),Real.sqrt (p.val 1),Real.sqrt z],?_,?_⟩
  · change (∑ i : Corner, (![Real.sqrt (p.val 0),Real.sqrt (p.val 1),Real.sqrt z] : Corner → ℝ) i ^ 2) = 1
    rw [Fin.sum_univ_three]
    change (Real.sqrt (p.val 0)) ^ 2 + (Real.sqrt (p.val 1)) ^ 2 + (Real.sqrt z) ^ 2 = 1
    rw [Real.sq_sqrt x0,Real.sq_sqrt x1,Real.sq_sqrt z0]
    dsimp [z]
    ring
  · intro i
    fin_cases i <;> exact Real.sqrt_nonneg _

private noncomputable def positive_octant_triangle : PositiveOctant ≃ₜ triangle where
  toFun := to_triangle
  invFun := from_triangle
  left_inv := by
    intro p
    apply Subtype.ext
    funext i
    fin_cases i
    · change Real.sqrt (p.val 0 ^ 2) = p.val 0
      rw [Real.sqrt_sq (p.property.2 0)]
    · change Real.sqrt (p.val 1 ^ 2) = p.val 1
      rw [Real.sqrt_sq (p.property.2 1)]
    · change Real.sqrt (1 - (p.val 0 ^ 2 + p.val 1 ^ 2)) = p.val 2
      rw [show 1 - (p.val 0 ^ 2 + p.val 1 ^ 2) = p.val 2 ^ 2 by linarith [octant_sum p],
        Real.sqrt_sq (p.property.2 2)]
  right_inv := by
    intro p
    have ⟨⟨x0,x1⟩,_⟩ := (triangle_mem p.val).1 p.property
    apply Subtype.ext
    funext i
    fin_cases i
    · exact Real.sq_sqrt x0
    · exact Real.sq_sqrt x1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous fun p : PositiveOctant => p.val 0 ^ 2
      exact ((continuous_apply (A := fun _ : Corner => ℝ) 0).comp continuous_subtype_val).pow 2
    · change Continuous fun p : PositiveOctant => p.val 1 ^ 2
      exact ((continuous_apply (A := fun _ : Corner => ℝ) 1).comp continuous_subtype_val).pow 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    have eval (j : Fin 2) : Continuous (fun p : triangle => p.val j) :=
      (coordinate j).continuous.comp continuous_subtype_val
    intro i
    fin_cases i
    · exact Real.continuous_sqrt.comp (eval 0)
    · exact Real.continuous_sqrt.comp (eval 1)
    · exact Real.continuous_sqrt.comp (continuous_const.sub ((eval 0).add (eval 1)))

private theorem octant_triangle_interior (p : PositiveOctant) :
    (positive_octant_triangle p).val ∈ interior triangle ↔ p ∈ openOctantPoints := by
  rw [triangle_interior]
  change ((0 < p.val 0 ^ 2 ∧ 0 < p.val 1 ^ 2) ∧ p.val 0 ^ 2 + p.val 1 ^ 2 < 1) ↔
    ∀ i : Corner, 0 < p.val i
  have equivalence (i : Corner) : 0 < p.val i ^ 2 ↔ 0 < p.val i := by
    constructor
    · intro square
      have h := p.property.2 i
      by_contra h'
      have eq : p.val i = 0 := le_antisymm (le_of_not_gt h') h
      simp [eq] at square
    · exact fun h => pow_pos h _
  have third : p.val 0 ^ 2 + p.val 1 ^ 2 < 1 ↔ 0 < p.val 2 ^ 2 := by
    rw [← sub_pos (a := 1) (b := p.val 0 ^ 2 + p.val 1 ^ 2)]
    rw [show 1 - (p.val 0 ^ 2 + p.val 1 ^ 2) = p.val 2 ^ 2 by linarith [octant_sum p]]
  rw [equivalence 0,equivalence 1,third,equivalence 2]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨⟨h 0,h 1⟩,h 2⟩

private theorem octant_closed_disk :
    ∃ e : PositiveOctant ≃ₜ closedBall (0 : SquarePlane) 1,
      ∀ p, (e p).val ∈ ball 0 1 ↔ p ∈ openOctantPoints := by
  have nonempty : (interior triangle).Nonempty := by
    refine ⟨fun _ => 1/3,(triangle_interior _).2 ?_⟩
    norm_num
  obtain ⟨h,opens,closed,_⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall triangle_convex nonempty triangle_bounded
  rw [triangle_closed.closure_eq] at closed
  refine ⟨positive_octant_triangle.trans ((h.isEmbedding.homeomorphImage triangle).trans
    (Homeomorph.setCongr closed)),?_⟩
  intro p
  change h (positive_octant_triangle p).val ∈ ball 0 1 ↔ p ∈ openOctantPoints
  rw [← opens]
  exact h.injective.mem_set_image.trans (octant_triangle_interior p)

private abbrev ModelBall (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
private abbrev ModelOpenBall (n : ℕ) := ball (0 : Fin n → ℝ) 1

private theorem one_dimensional_dist (f : Fin 1 → ℝ) : dist f 0 = |f 0| := by
  apply le_antisymm
  · apply (dist_pi_le_iff (abs_nonneg _)).2
    intro i
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  · simpa [Real.dist_eq] using (dist_le_pi_dist f 0 0)

private noncomputable def interval_on_ball : Set.Icc (0 : ℝ) 1 ≃ₜ ModelBall 1 where
  toFun t := ⟨fun _ => 2 * t.val - 1,by
    rw [mem_closedBall,one_dimensional_dist]
    exact abs_le.2 ⟨by linarith [t.property.1],by linarith [t.property.2]⟩⟩
  invFun f := ⟨(f.val 0 + 1) / 2,by
    have bound := f.property
    rw [mem_closedBall,one_dimensional_dist,abs_le] at bound
    exact ⟨by linarith [bound.1],by linarith [bound.2]⟩⟩
  left_inv t := Subtype.ext (by change (2 * t.val - 1 + 1) / 2 = t.val; ring)
  right_inv f := by
    apply Subtype.ext
    funext i
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    change 2 * ((f.val 0 + 1) / 2) - 1 = f.val 0
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    exact fun _ => (continuous_const.mul continuous_subtype_val).sub continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    have eval := (continuous_apply (A := fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val : Continuous (Subtype.val : ModelBall 1 → _))
    exact (eval.add continuous_const).div_const 2

private theorem interval_open_ball (t : Set.Icc (0 : ℝ) 1) :
    (interval_on_ball t).val ∈ ModelOpenBall 1 ↔ 0 < t.val ∧ t.val < 1 := by
  rw [mem_ball,one_dimensional_dist]
  change |2 * t.val - 1| < 1 ↔ _
  rw [abs_lt]
  constructor <;> rintro ⟨low,high⟩ <;> exact ⟨by linarith,by linarith⟩

private theorem edge_open_coordinates (e : Edge) (p : ClosedEdgeInterior e) :
    (interval_on_ball (closed_edge_interval e p)).val ∈ ModelOpenBall 1 ↔
      OpenSide p.val (transverse (lowerCorners e)) := by
  rw [interval_open_ball]
  constructor
  · intro t
    have side := interval_interior_is_open_side e (closed_edge_interval e p) t
    rwa [(closed_edge_interval e).symm_apply_apply] at side
  · intro h
    have a := h.2 _ (Ne.symm (lower_transverse_off_ends e).1)
    have b := h.2 _ (Ne.symm (lower_transverse_off_ends e).2)
    change 0 < p.val.val (lowerCorners e true)^2 ∧ p.val.val (lowerCorners e true)^2 < 1
    exact ⟨sq_pos_of_ne_zero b,by linarith [lower_coordinates_sq_sum e p,sq_pos_of_ne_zero a]⟩

private noncomputable def closedBallEquiv (n : ℕ) {T : Set CompletedFrameSpace}
    (h : ModelBall n ≃ₜ T) (fallback : CompletedFrameSpace) :
    PartialEquiv (Fin n → ℝ) CompletedFrameSpace := by
  classical
  exact
    { toFun := fun x => if hx : x ∈ ModelBall n then (h ⟨x,hx⟩).val else fallback
      invFun := fun y => if hy : y ∈ T then (h.symm ⟨y,hy⟩).val else 0
      source := ModelBall n
      target := T
      map_source' := by intro x hx; simp [hx]
      map_target' := by intro y hy; simp [hy]
      left_inv' := by
        intro x hx
        rw [dite_eq_left hx,dite_eq_left (h ⟨x,hx⟩).property]
        exact congrArg Subtype.val (h.symm_apply_apply ⟨x,hx⟩)
      right_inv' := by
        intro y hy
        rw [dite_eq_left hy,dite_eq_left (h.symm ⟨y,hy⟩).property]
        exact congrArg Subtype.val (h.apply_symm_apply ⟨y,hy⟩) }

private theorem closedBallEquiv_apply (n : ℕ) {T : Set CompletedFrameSpace}
    (h : ModelBall n ≃ₜ T) (fallback : CompletedFrameSpace) (x : ModelBall n) :
    closedBallEquiv n h fallback x.val = (h x).val := by
  unfold closedBallEquiv
  exact dite_eq_left x.property

private noncomputable def ballCharacteristic (n : ℕ) {T : Set CompletedFrameSpace}
    (h : ModelBall n ≃ₜ T) (fallback : CompletedFrameSpace) :
    PartialEquiv (Fin n → ℝ) CompletedFrameSpace :=
  (closedBallEquiv n h fallback).restr (ModelOpenBall n)

private theorem ball_characteristic_source (n : ℕ) {T : Set CompletedFrameSpace}
    (h : ModelBall n ≃ₜ T) (fallback : CompletedFrameSpace) :
    (ballCharacteristic n h fallback).source = ModelOpenBall n := by
  rw [ballCharacteristic,PartialEquiv.restr_source]
  exact inter_eq_right.mpr ball_subset_closedBall

private theorem ball_characteristic_continuous (n : ℕ) {T : Set CompletedFrameSpace}
    (h : ModelBall n ≃ₜ T) (fallback : CompletedFrameSpace) :
    ContinuousOn (ballCharacteristic n h fallback) (ModelBall n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_subtype_val.comp h.continuous).congr
  exact fun x => (closedBallEquiv_apply n h fallback x).symm

private theorem ball_characteristic_continuous_symm (n : ℕ) {T : Set CompletedFrameSpace}
    (h : ModelBall n ≃ₜ T) (fallback : CompletedFrameSpace) :
    ContinuousOn (ballCharacteristic n h fallback).symm (ballCharacteristic n h fallback).target := by
  classical
  apply ContinuousOn.mono _ (Set.inter_subset_left (s := T))
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_subtype_val.comp h.symm.continuous).congr
  intro y
  change _ = (if hy : y.val ∈ T then (h.symm ⟨y.val,hy⟩).val else 0)
  rw [dite_eq_left y.property]; rfl

private theorem characteristic_image (n : ℕ) {T : Set CompletedFrameSpace}
    (h : ModelBall n ≃ₜ T) (fallback : CompletedFrameSpace) {s : Set (Fin n → ℝ)}
    (sub : s ⊆ ModelBall n) :
    ballCharacteristic n h fallback '' s = {y | ∃ x : ModelBall n, x.val ∈ s ∧ (h x).val = y} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,sub hx⟩,hx,(closedBallEquiv_apply n h fallback ⟨x,sub hx⟩).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,closedBallEquiv_apply n h fallback x⟩

private noncomputable def embeddedCharacteristic (n : ℕ) {A : Type*} [TopologicalSpace A]
    (e : A ≃ₜ ModelBall n) {f : A → CompletedFrameSpace} (embed : IsEmbedding f)
    (fallback : CompletedFrameSpace) : PartialEquiv (Fin n → ℝ) CompletedFrameSpace :=
  ballCharacteristic n (e.symm.trans embed.toHomeomorph) fallback

private theorem embedded_characteristic_image (n : ℕ) {A : Type*} [TopologicalSpace A]
    (e : A ≃ₜ ModelBall n) {f : A → CompletedFrameSpace} (embed : IsEmbedding f)
    (fallback : CompletedFrameSpace) {s : Set (Fin n → ℝ)} (sub : s ⊆ ModelBall n) :
    embeddedCharacteristic n e embed fallback '' s = f '' {a | (e a).val ∈ s} := by
  rw [embeddedCharacteristic,characteristic_image n _ _ sub]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨e.symm x,?_,rfl⟩
    change (e (e.symm x)).val ∈ s
    rwa [e.apply_symm_apply]
  · rintro ⟨a,hx,rfl⟩
    exact ⟨e a,hx,congrArg f (e.symm_apply_apply a)⟩

private noncomputable def vertexCharacteristic (v : VertexCellIndex) :
    PartialEquiv (Fin 0 → ℝ) CompletedFrameSpace :=
  embeddedCharacteristic 0 (.refl _) (IsEmbedding.of_subsingleton (fun _ : ModelBall 0 => vertexCell v))
    (vertexCell v)

private noncomputable def edgeCharacteristic (e : LiftedEdges) :
    PartialEquiv (Fin 1 → ℝ) CompletedFrameSpace :=
  embeddedCharacteristic 1 ((closed_edge_interval e.1).trans interval_on_ball)
    (edge_cell_closed_embedding e.1 e.2).isEmbedding
    (edgeCell e.1 e.2 ((closed_edge_interval e.1).symm ⟨0,le_rfl,zero_le_one⟩))

private noncomputable def faceCharacteristic (f : ReachableChart) :
    PartialEquiv (Fin 2 → ℝ) CompletedFrameSpace :=
  let e := Classical.choose octant_closed_disk
  embeddedCharacteristic 2 e (face_cell_closed_embedding f).isEmbedding
    (faceCell f (e.symm ⟨0,by simp⟩))

private theorem vertex_image (v : VertexCellIndex) {s : Set (Fin 0 → ℝ)}
    (sub : s ⊆ ModelBall 0) (nonempty : s.Nonempty) :
    vertexCharacteristic v '' s = {vertexCell v} := by
  unfold vertexCharacteristic
  rw [embedded_characteristic_image 0 _ _ _ sub]
  obtain ⟨x,hx⟩ := nonempty
  ext y
  constructor
  · rintro ⟨_,_,rfl⟩
    exact mem_singleton _
  · rintro rfl
    exact ⟨⟨x,sub hx⟩,hx,rfl⟩

private theorem vertex_open_image (v : VertexCellIndex) :
    vertexCharacteristic v '' ModelOpenBall 0 = {vertexCell v} :=
  vertex_image v ball_subset_closedBall ⟨0,by simp⟩

private theorem edge_open_image (e : LiftedEdges) :
    edgeCharacteristic e '' ModelOpenBall 1 = openEdgeCell e := by
  unfold edgeCharacteristic openEdgeCell
  rw [embedded_characteristic_image 1 _ _ _ ball_subset_closedBall]
  congr 1
  ext p
  exact edge_open_coordinates e.1 p

private theorem face_open_image (f : ReachableChart) :
    faceCharacteristic f '' ModelOpenBall 2 = interiorOfChart f := by
  unfold faceCharacteristic
  dsimp only
  rw [embedded_characteristic_image 2 _ _ _ ball_subset_closedBall]
  change (faceCell f '' {p | ((Classical.choose octant_closed_disk) p).val ∈ ModelOpenBall 2}) =
    faceCell f '' openOctantPoints
  congr 1
  ext p
  exact Classical.choose_spec octant_closed_disk p

private theorem closed_image (n : ℕ) {A : Type*} [TopologicalSpace A]
    (e : A ≃ₜ ModelBall n) {f : A → CompletedFrameSpace} (embed : IsEmbedding f)
    (fallback : CompletedFrameSpace) :
    embeddedCharacteristic n e embed fallback '' ModelBall n = range f := by
  rw [embedded_characteristic_image n e embed fallback Subset.rfl]
  have all : {a | (e a).val ∈ ModelBall n} = univ := eq_univ_of_forall fun a => (e a).property
  rw [all,image_univ]

private theorem face_closed_image (f : ReachableChart) :
    faceCharacteristic f '' ModelBall 2 = range (faceCell f) := closed_image 2 _ _ _

private theorem zero_sphere_empty : sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro x hx
  have equal : x = 0 := Subsingleton.elim _ _
  change dist x 0 = 1 at hx
  rw [equal,dist_self] at hx
  norm_num at hx

private theorem edge_closed_not_face (e : LiftedEdges) (x : ClosedEdgeInterior e.1) :
    edgeCell e.1 e.2 x ∉ developedOpenFaces := by
  let a := (closedEdgeGraph e.1 e.2 x).1
  let k := transverse (lowerCorners e.1)
  let π := a.1.val.2.1
  have coord : (completedDevelopment (edgeCell e.1 e.2 x)).val (π k) =
      signValue (a.1.val.2.2 k) * x.val.val k := by
    change signValue (a.1.val.2.2 (π.symm (π k))) * x.val.val (π.symm (π k)) = _
    rw [π.symm_apply_apply]
  have value := x.property
  change x.val.val k = 0 at value
  intro inside
  exact inside (π k) (by rw [coord,value,mul_zero])

private theorem edge_closed_on_regular (e : LiftedEdges) (x : ClosedEdgeInterior e.1)
    (regular : edgeCell e.1 e.2 x ∈ regularEdges) :
    OpenSide x.val (transverse (lowerCorners e.1)) := by
  let a := (closedEdgeGraph e.1 e.2 x).1
  let k := transverse (lowerCorners e.1)
  let π := a.1.val.2.1
  have coord : (completedDevelopment (edgeCell e.1 e.2 x)).val (π k) =
      signValue (a.1.val.2.2 k) * x.val.val k := by
    change signValue (a.1.val.2.2 (π.symm (π k))) * x.val.val (π.symm (π k)) = _
    rw [π.symm_apply_apply]
  have value := x.property
  change x.val.val k = 0 at value
  obtain ⟨j,zero,nonzero⟩ := regular
  have same : π k = j := by
    by_contra different
    exact nonzero _ different (by rw [coord,value,mul_zero])
  rw [← same] at zero nonzero
  have side := target_open_side_in_chart a (inSphere a.1 a.2) rfl (π k) zero nonzero
  change OpenSide x.val (π.symm (π k)) at side
  rwa [π.symm_apply_apply] at side

private theorem edge_boundary_vertices (e : LiftedEdges) :
    MapsTo (edgeCharacteristic e) (sphere 0 1) developedVertices := by
  intro p boundary
  have target : (edgeCharacteristic e) p ∈ (edgeCharacteristic e) '' sphere 0 1 :=
    mem_image_of_mem _ boundary
  unfold edgeCharacteristic at target
  rw [embedded_characteristic_image 1 _ _ _ sphere_subset_closedBall] at target
  obtain ⟨x,hx,equal⟩ := target
  change edgeCell e.1 e.2 x = (edgeCharacteristic e) p at equal
  rw [← equal]
  have whole : edgeCell e.1 e.2 x ∈ (developedOpenFaces ∪ regularEdges) ∪ developedVertices := by
    rw [cells_exhaust_completed_space]
    exact mem_univ _
  rcases whole with (face | edge) | vertex
  · exact (edge_closed_not_face e x face).elim
  · have inside := (edge_open_coordinates e.1 x).2 (edge_closed_on_regular e x edge)
    exact (Set.disjoint_left.1 sphere_disjoint_ball hx inside).elim
  · exact vertex

private theorem face_boundary_edges_or_vertices (f : ReachableChart) :
    MapsTo (faceCharacteristic f) (sphere 0 1) (regularEdges ∪ developedVertices) := by
  intro p boundary
  have target : (faceCharacteristic f) p ∈ (faceCharacteristic f) '' sphere 0 1 :=
    mem_image_of_mem _ boundary
  unfold faceCharacteristic at target
  dsimp only at target
  rw [embedded_characteristic_image 2 _ _ _ sphere_subset_closedBall] at target
  obtain ⟨x,hx,equal⟩ := target
  change faceCell f x = (faceCharacteristic f) p at equal
  rw [← equal]
  have whole : faceCell f x ∈ (developedOpenFaces ∪ regularEdges) ∪ developedVertices := by
    rw [cells_exhaust_completed_space]
    exact mem_univ _
  rcases whole with (face | edge) | vertex
  · have nonzero := target_interior_chart_interior ⟨f,x⟩ face
    have positive : x ∈ openOctantPoints := fun j =>
      lt_of_le_of_ne (x.property.2 j) (nonzero j).symm
    have inside := (Classical.choose_spec octant_closed_disk x).2 positive
    exact (Set.disjoint_left.1 sphere_disjoint_ball hx inside).elim
  · exact Or.inl edge
  · exact Or.inr vertex

private abbrev sphericalCellIndex : ℕ → Type
  | 0 => VertexCellIndex
  | 1 => LiftedEdges
  | 2 => ReachableChart
  | _ + 3 => PEmpty

private noncomputable def sphericalCharacteristic :
    (n : ℕ) → sphericalCellIndex n → PartialEquiv (Fin n → ℝ) CompletedFrameSpace
  | 0,v => vertexCharacteristic v
  | 1,e => edgeCharacteristic e
  | 2,f => faceCharacteristic f
  | _ + 3,z => z.elim

private theorem cells_empty_above_two : ∀ n ≥ 3, IsEmpty (sphericalCellIndex n) := by
  intro n hn
  match n with
  | 0 | 1 | 2 => omega
  | n + 3 => exact PEmpty.instIsEmpty

private theorem cell_finite : ∀ n, Finite (sphericalCellIndex n)
  | 0 => (inferInstance : Finite VertexCellIndex)
  | 1 => (inferInstance : Finite LiftedEdges)
  | 2 => (inferInstance : Finite ReachableChart)
  | _ + 3 => (inferInstance : Finite PEmpty.{1})

private theorem characteristic_source (n : ℕ) (a : sphericalCellIndex n) :
    (sphericalCharacteristic n a).source = ModelOpenBall n := by
  match n with
  | 0 => exact ball_characteristic_source 0 _ _
  | 1 => exact ball_characteristic_source 1 _ _
  | 2 => exact ball_characteristic_source 2 _ _
  | n + 3 => exact a.elim

private theorem characteristic_continuous (n : ℕ) (a : sphericalCellIndex n) :
    ContinuousOn (sphericalCharacteristic n a) (ModelBall n) := by
  match n with
  | 0 => exact ball_characteristic_continuous 0 _ _
  | 1 => exact ball_characteristic_continuous 1 _ _
  | 2 => exact ball_characteristic_continuous 2 _ _
  | n + 3 => exact a.elim

private theorem characteristic_continuous_symm (n : ℕ) (a : sphericalCellIndex n) :
    ContinuousOn (sphericalCharacteristic n a).symm (sphericalCharacteristic n a).target := by
  match n with
  | 0 => exact ball_characteristic_continuous_symm 0 _ _
  | 1 => exact ball_characteristic_continuous_symm 1 _ _
  | 2 => exact ball_characteristic_continuous_symm 2 _ _
  | n + 3 => exact a.elim

private theorem vertex_open_subset (v : VertexCellIndex) : {vertexCell v} ⊆ developedVertices := by
  rw [← vertex_cell_range]
  exact singleton_subset_iff.2 (mem_range_self v)

private theorem edge_open_subset (e : LiftedEdges) : openEdgeCell e ⊆ regularEdges := by
  rw [← spherical_edge_cell_partition.1]
  exact subset_iUnion openEdgeCell e

private theorem face_open_subset (f : ReachableChart) : interiorOfChart f ⊆ developedOpenFaces := by
  rw [← open_faces_cover_face_stratum]
  exact subset_iUnion interiorOfChart f

private theorem characteristic_pairwise_disjoint :
    (univ : Set (Σ n, sphericalCellIndex n)).PairwiseDisjoint
      (fun a => sphericalCharacteristic a.1 a.2 '' ModelOpenBall a.1) := by
  rintro ⟨n,a⟩ _ ⟨m,b⟩ _ distinct
  match n,m with
  | 0,0 =>
    change Disjoint (vertexCharacteristic a '' ModelOpenBall 0) (vertexCharacteristic b '' ModelOpenBall 0)
    rw [vertex_open_image,vertex_open_image]
    simpa only [Set.disjoint_singleton] using (fun eq => distinct (congrArg (Sigma.mk 0) (vertex_cell_injective eq)) :
      vertexCell a ≠ vertexCell b)
  | 0,1 =>
    change Disjoint (vertexCharacteristic a '' ModelOpenBall 0) (edgeCharacteristic b '' ModelOpenBall 1)
    rw [vertex_open_image,edge_open_image]
    exact edge_vertex_disjoint.symm.mono (vertex_open_subset a) (edge_open_subset b)
  | 0,2 =>
    change Disjoint (vertexCharacteristic a '' ModelOpenBall 0) (faceCharacteristic b '' ModelOpenBall 2)
    rw [vertex_open_image,face_open_image]
    exact face_vertex_disjoint.symm.mono (vertex_open_subset a) (face_open_subset b)
  | 1,0 =>
    change Disjoint (edgeCharacteristic a '' ModelOpenBall 1) (vertexCharacteristic b '' ModelOpenBall 0)
    rw [edge_open_image,vertex_open_image]
    exact edge_vertex_disjoint.mono (edge_open_subset a) (vertex_open_subset b)
  | 1,1 =>
    change Disjoint (edgeCharacteristic a '' ModelOpenBall 1) (edgeCharacteristic b '' ModelOpenBall 1)
    rw [edge_open_image,edge_open_image]
    exact open_edge_cells_disjoint (mem_univ a) (mem_univ b) (fun eq => distinct (congrArg (Sigma.mk 1) eq))
  | 1,2 =>
    change Disjoint (edgeCharacteristic a '' ModelOpenBall 1) (faceCharacteristic b '' ModelOpenBall 2)
    rw [edge_open_image,face_open_image]
    exact face_edge_disjoint.symm.mono (edge_open_subset a) (face_open_subset b)
  | 2,0 =>
    change Disjoint (faceCharacteristic a '' ModelOpenBall 2) (vertexCharacteristic b '' ModelOpenBall 0)
    rw [face_open_image,vertex_open_image]
    exact face_vertex_disjoint.mono (face_open_subset a) (vertex_open_subset b)
  | 2,1 =>
    change Disjoint (faceCharacteristic a '' ModelOpenBall 2) (edgeCharacteristic b '' ModelOpenBall 1)
    rw [face_open_image,edge_open_image]
    exact face_edge_disjoint.mono (face_open_subset a) (edge_open_subset b)
  | 2,2 =>
    change Disjoint (faceCharacteristic a '' ModelOpenBall 2) (faceCharacteristic b '' ModelOpenBall 2)
    rw [face_open_image,face_open_image]
    exact open_face_cells_disjoint (mem_univ a) (mem_univ b) (fun eq => distinct (congrArg (Sigma.mk 2) eq))
  | _,m+3 => exact b.elim
  | n+3,_ => exact a.elim

private theorem vertex_attaches_below (n : ℕ) (hn : 0 < n) :
    developedVertices ⊆ ⋃ m, ⋃ (_ : m < n), ⋃ b, sphericalCharacteristic m b '' ModelBall m := by
  rw [← vertex_cell_range]
  rintro _ ⟨v,rfl⟩
  refine mem_iUnion.2 ⟨0,mem_iUnion.2 ⟨hn,mem_iUnion.2 ⟨v,?_⟩⟩⟩
  apply image_mono ball_subset_closedBall
  change vertexCell v ∈ vertexCharacteristic v '' ModelOpenBall 0
  rw [vertex_open_image]
  exact mem_singleton _

private theorem edge_attaches_below_two :
    regularEdges ⊆ ⋃ m, ⋃ (_ : m < 2), ⋃ b, sphericalCharacteristic m b '' ModelBall m := by
  rw [← spherical_edge_cell_partition.1]
  intro p hp
  obtain ⟨e,he⟩ := mem_iUnion.1 hp
  refine mem_iUnion.2 ⟨1,mem_iUnion.2 ⟨by decide,mem_iUnion.2 ⟨e,?_⟩⟩⟩
  apply image_mono ball_subset_closedBall
  change p ∈ edgeCharacteristic e '' ModelOpenBall 1
  rwa [edge_open_image]

private theorem characteristic_attaches (n : ℕ) (a : sphericalCellIndex n) :
    MapsTo (sphericalCharacteristic n a) (sphere 0 1)
      (⋃ m, ⋃ (_ : m < n), ⋃ b, sphericalCharacteristic m b '' ModelBall m) := by
  match n with
  | 0 =>
    rw [zero_sphere_empty]
    exact mapsTo_empty _ _
  | 1 => exact (edge_boundary_vertices a).mono_right (vertex_attaches_below 1 (by decide))
  | 2 =>
    exact (face_boundary_edges_or_vertices a).mono_right
      (union_subset edge_attaches_below_two (vertex_attaches_below 2 (by decide)))
  | n + 3 => exact a.elim

private theorem characteristic_closed_cover :
    (⋃ n, ⋃ a, sphericalCharacteristic n a '' ModelBall n) = univ := by
  apply eq_univ_of_forall
  intro p
  have coverage : p ∈ ⋃ f, range (faceCell f) := by
    rw [closed_face_cells_cover]
    exact mem_univ _
  obtain ⟨f,present⟩ := mem_iUnion.1 coverage
  refine mem_iUnion.2 ⟨2,mem_iUnion.2 ⟨f,?_⟩⟩
  change p ∈ faceCharacteristic f '' ModelBall 2
  rwa [face_closed_image]

@[instance_reducible] private noncomputable def completedFiniteCW : CWComplex (univ : Set CompletedFrameSpace) :=
  CWComplex.mkFinite _ sphericalCellIndex sphericalCharacteristic
    (Filter.eventually_atTop.2 ⟨3,cells_empty_above_two⟩) cell_finite characteristic_source
    characteristic_continuous characteristic_continuous_symm characteristic_pairwise_disjoint
    characteristic_attaches characteristic_closed_cover

/-- The filled surface itself carries the finite CW structure with 48 vertices,
288 edges, and 192 faces induced by the octant gluing. -/
theorem completed_development_finite_CW :
    ∃ cw : CWComplex (univ : Set CompletedFrameSpace),
      letI := cw
      CWComplex.Finite (univ : Set CompletedFrameSpace) ∧
      Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 0) = 48 ∧
      Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 1) = 288 ∧
      Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 2) = 192 ∧
      ∀ n ≥ 3, IsEmpty (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) n) := by
  refine ⟨completedFiniteCW,?_,?_,?_,?_,cells_empty_above_two⟩
  · exact CWComplex.finite_mkFinite _ sphericalCellIndex sphericalCharacteristic
      (Filter.eventually_atTop.2 ⟨3,cells_empty_above_two⟩) cell_finite characteristic_source
      characteristic_continuous characteristic_continuous_symm characteristic_pairwise_disjoint
      characteristic_attaches characteristic_closed_cover
  · change Nat.card VertexCellIndex = 48
    rw [Nat.card_eq_fintype_card,vertex_cell_cardinality]
  · change Nat.card LiftedEdges = 288
    rw [Nat.card_eq_fintype_card,actual_frame_cell_counts.2.1]
  · change Nat.card ReachableChart = 192
    rw [Nat.card_eq_fintype_card,Fintype.card_congr face_index_equivalence,actual_frame_cell_counts.2.2]

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
