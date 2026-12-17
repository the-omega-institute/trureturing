/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/MeshBend
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal mesh bend lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.GenericSegment
import D5.S3.Geometry.PlanarTriangulation.Descent.IntervalBend

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

/-- If some triangular face is not supported from below, the interpolated
    heights bend down across two faces that share an edge. -/
theorem unsupported_mesh_has_bend {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (T : Mesh (range p))
    (hn : ¬ globallySupported p h T) :
    ∃ (A B : Set Point) (f g : Point →ᵃ[ℝ] ℝ) (x y : Point) (s t r : ℝ),
      A ∈ T.val ∧ B ∈ T.val ∧ A ≠ B ∧ (A ∩ B).ncard = 2 ∧
      EqOn (meshHeight p hp hgp h T) f (convexHull ℝ A) ∧
      EqOn (meshHeight p hp hgp h T) g (convexHull ℝ B) ∧
      AffineMap.lineMap x y s ∈ convexHull ℝ A ∧
      AffineMap.lineMap x y t ∈ convexHull ℝ (A ∩ B) ∧
      AffineMap.lineMap x y r ∈ convexHull ℝ B ∧ s < t ∧ t < r ∧
      f (AffineMap.lineMap x y s) < g (AffineMap.lineMap x y s) ∧
      g (AffineMap.lineMap x y r) < f (AffineMap.lineMap x y r) := by
  classical
  have ht : T.val.Finite :=
    (finite_range p).powerset.subset fun A hA => (T.property.1 A hA).1
  let _ := ht.to_subtype
  let vertices (A : T.val) := univ.filter (fun i => p i ∈ A.val)
  have heq (A : T.val) : p '' (vertices A : Set ι) = A.val := by
    have he : (vertices A : Set ι) = p ⁻¹' A.val := by ext i; simp [vertices]
    rw [he]
    exact image_preimage_eq_of_subset (T.property.1 A A.property).1
  have hcard (A : T.val) : (vertices A).card = 3 := by
    have hc := (T.property.1 A A.property).2
    rw [← heq A,ncard_image_of_injective _ hp,ncard_coe_finset] at hc
    exact hc
  have hAI (A : T.val) : AffineIndependent ℝ (fun i : vertices A => p i) :=
    (affineIndepOn_iff_image (k := ℝ) hp.injOn).mpr
      (hgp _ (image_subset_range _ _) (by rw [heq A]; exact (T.property.1 A A.property).2))
  choose f hf using fun A : T.val => exists_face_plane p h _ (hcard A) (hAI A)
  have face_interp (A : T.val) : EqOn (meshHeight p hp hgp h T) (f A) (convexHull ℝ A.val) := by
    have hA : indexedMesh p T (vertices A) := by unfold indexedMesh; rw [heq]; exact A.property
    rw [← heq A]
    exact meshHeight_eq_face_plane p hp hgp h T (vertices A) hA (f A) (hf A)
  have hbad : ∃ A : T.val, ∃ i, h i < f A (p i) := by
    by_contra! hall
    apply hn
    intro S hS
    let A : T.val := ⟨p '' (S : Set ι),hS⟩
    refine ⟨f A,fun i hi => hf A i ?_,hall A⟩
    exact mem_filter.mpr ⟨mem_univ _,⟨i,hi,rfl⟩⟩
  obtain ⟨A,i,hi⟩ := hbad
  let y := p i
  obtain ⟨x,hx,hxy,havoid⟩ := exists_segment_avoiding_vertices (finite_range p)
    (triangle_full_dimensional hgp (T.property.1 A A.property).1 (T.property.1 A A.property).2) y
  let L : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap x y
  have hcL : Continuous L := L.continuous_of_finiteDimensional
  let J (B : T.val) := Set.Icc 0 1 ∩ (L ⁻¹' convexHull ℝ B.val)
  let b (B : T.val) := f B x
  let m (B : T.val) := f B y - f B x
  have affine_eq (B : T.val) (t : ℝ) : f B (L t) = m B * t + b B := by
    dsimp [L,m,b]
    rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_module]
    change (1 - t) * f B x + t * f B y = (f B y - f B x) * t + f B x
    ring
  have hcompact (B : T.val) : IsCompact (J B) := isCompact_Icc.inter_right
    (((finite_range p).subset (T.property.1 B B.property).1).isClosed_convexHull (𝕜 := ℝ) |>.preimage hcL)
  have hconv (B : T.val) : Convex ℝ (J B) :=
    (convex_Icc 0 1).inter ((convex_convexHull ℝ B.val).affine_preimage L)
  have hcover : Set.Icc 0 1 ⊆ ⋃ B, J B := by
    intro t ht
    have hxP := (convexHull_mono (T.property.1 A A.property).1) (interior_subset hx)
    have hyP := subset_convexHull ℝ (range p) (mem_range_self i)
    have htL : L t ∈ convexHull ℝ (range p) := by
      rw [show L t = (1-t) • x + t • y from AffineMap.lineMap_apply_module x y t]
      exact (convex_convexHull ℝ (range p)) hxP hyP (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    obtain ⟨B,hB,htB⟩ := T.property.2.2.1 _ htL
    exact mem_iUnion.mpr ⟨⟨B,hB⟩,ht,htB⟩
  have hval (B : T.val) (t : ℝ) (ht : t ∈ J B) :
      meshHeight p hp hgp h T (L t) = m B * t + b B :=
    (face_interp B ht.2).trans (affine_eq B t)
  have hxopen : (0 : ℝ) ∈ L ⁻¹' interior (convexHull ℝ A.val) := by simpa [L] using hx
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hcL) 0 hxopen
  let δ := min (ε/2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hstart : Set.Icc 0 δ ⊆ J A := by
    intro t ht
    have hb : t ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans_lt hδε
    refine ⟨⟨ht.1,ht.2.trans hδ₁⟩,?_⟩
    change L t ∈ convexHull ℝ A.val
    exact interior_subset (he hb)
  have hend : meshHeight p hp hgp h T (L 1) < m A + b A := by
    rw [show L 1 = y from AffineMap.lineMap_apply_one x y]
    dsimp [y,m,b]
    rw [meshHeight_at_vertex,sub_add_cancel]
    exact hi
  obtain ⟨B,C,t,s,r,htB,htC,hsB,hrC,hst,htr,hm⟩ :=
    downward_bend_of_not_supported J m b (fun t => meshHeight p hp hgp h T (L t))
      hcompact hconv (fun _ _ ht => ht.1) hcover hval A hδ hstart hend
  have hBC : B.val ≠ C.val := fun e => (ne_of_lt hm) (congrArg m (Subtype.ext e)).symm
  have htX : L t ∈ convexHull ℝ (B.val ∩ C.val) := by
    rw [← T.property.2.2.2 B B.property C C.property]
    exact ⟨htB.2,htC.2⟩
  have hfinter := (hval B t htB).symm.trans (hval C t htC)
  have htx : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hsB.1.1.trans_lt hst,htr.trans_le hrC.1.2⟩
  have hnod : L t ∉ B.val ∩ C.val :=
    fun hx => havoid t htx ((T.property.1 B B.property).1 hx.1)
  have hcardX : (B.val ∩ C.val).ncard = 2 := by
    have hfB := (finite_range p).subset (T.property.1 B B.property).1
    have hfC := (finite_range p).subset (T.property.1 C C.property).1
    have hfX := hfB.inter_of_left C.val
    have hl : (B.val ∩ C.val).ncard ≤ 3 :=
      (ncard_inter_le_ncard_left B.val C.val hfB).trans (T.property.1 B B.property).2.le
    have hneq : (B.val ∩ C.val).ncard ≠ 3 := by
      intro he
      have h1 : B.val ∩ C.val = B.val :=
        eq_of_subset_of_ncard_le inter_subset_left (by rw [he,(T.property.1 B B.property).2]) hfB
      have h2 : B.val ∩ C.val = C.val :=
        eq_of_subset_of_ncard_le inter_subset_right (by rw [he,(T.property.1 C C.property).2]) hfC
      exact hBC (h1.symm.trans h2)
    have hlo : ¬ (B.val ∩ C.val).ncard ≤ 1 := by
      intro hc
      rcases (ncard_le_one_iff_eq hfX).mp hc with e | ⟨a,e⟩
      · simp [e] at htX
      · rw [e,convexHull_singleton] at htX
        exact hnod (by rw [e]; exact htX)
    omega
  refine ⟨B,C,f B,f C,x,y,s,t,r,B.property,C.property,hBC,hcardX,
    face_interp B,face_interp C,hsB.2,htX,hrC.2,hst,htr,?_,?_⟩
  · rw [affine_eq B,affine_eq C]
    nlinarith only [hfinter,mul_pos (sub_pos.mpr hm) (sub_pos.mpr hst)]
  · rw [affine_eq B,affine_eq C]
    nlinarith only [hfinter,mul_pos (sub_pos.mpr hm) (sub_pos.mpr htr)]

end D5.S3.Geometry.PlanarTriangulation
