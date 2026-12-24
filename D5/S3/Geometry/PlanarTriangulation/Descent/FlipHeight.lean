/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/FlipHeight
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal flip height lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.BendVertices

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

theorem meshes_agree_on_common_face {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (T U : Mesh (range p))
    {A : Set Point} (hA : A ∈ T.val) (hB : A ∈ U.val) :
    EqOn (meshHeight p hp hgp h T) (meshHeight p hp hgp h U) (convexHull ℝ A) := by
  obtain ⟨f,hfs,hf⟩ := mesh_face_plane p hp hgp h T hA
  obtain ⟨g,hgs,hg⟩ := mesh_face_plane p hp hgp h U hB
  intro x hx
  have hv (x : Point) (hx : x ∈ A) : f x = g x := by
    obtain ⟨i,rfl⟩ := (T.property.1 A hA).1 hx
    exact (hfs i hx).trans (hgs i hx).symm
  have he := le_antisymm
    (affine_le_on_hull f g (fun x hx => (hv x hx).le) x hx)
    (affine_le_on_hull g f (fun x hx => (hv x hx).ge) x hx)
  rw [hf hx,hg hx,he]

/-- The prescribed exchange weakly lowers the mesh height on the hull and strictly lowers it exactly in the interior of the exchanged quadrilateral. -/
theorem flip_lowers_interpolant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (T : Mesh (range p))
    (e : Fin 4 ↪ ι) (f : Point →ᵃ[ℝ] ℝ)
    (hf0 : h (e 0) < f (p (e 0)))
    (hc : (openSegment ℝ (p (e 0)) (p (e 1)) ∩ openSegment ℝ (p (e 2)) (p (e 3))).Nonempty)
    (hA : range (p ∘ e) \ {p (e 0)} ∈ T.val) (hB : range (p ∘ e) \ {p (e 1)} ∈ T.val)
    (hTf : EqOn (meshHeight p hp hgp h T) f (convexHull ℝ (range (p ∘ e) \ {p (e 0)}))) :
    ∃ U : Mesh (range p), DiagonalFlip (range p) T.val U.val ∧
      U.val = (T.val \ {range (p ∘ e) \ {p (e 0)}, range (p ∘ e) \ {p (e 1)}}) ∪
        {range (p ∘ e) \ {p (e 2)}, range (p ∘ e) \ {p (e 3)}} ∧
      (∀ x, meshHeight p hp hgp h U x ≤ meshHeight p hp hgp h T x) ∧
      ∀ x, meshHeight p hp hgp h U x < meshHeight p hp hgp h T x ↔
        x ∈ interior (convexHull ℝ (range (p ∘ e))) := by
  let q : Fin 4 → Point := p ∘ e
  have hq : Function.Injective q := hp.comp e.injective
  have hqsub : range q ⊆ range p := by rintro _ ⟨i,rfl⟩; exact mem_range_self (e i)
  let A := range q \ {q 0}
  let B := range q \ {q 1}
  have hf (i : Fin 4) (hi : i ≠ 0) : f (p (e i)) = h (e i) := by
    have hmem : p (e i) ∈ A := ⟨mem_range_self i, fun he => hi (hq he)⟩
    rw [← hTf (subset_convexHull ℝ A hmem), meshHeight_at_vertex]
  obtain ⟨g, hgface, hTg⟩ := mesh_face_plane p hp hgp h T hB
  have hg (i : Fin 4) (hi : i ≠ 1) : g (p (e i)) = h (e i) :=
    hgface (e i) ⟨mem_range_self i, fun he => hi (hq he)⟩
  have hg1 : h (e 1) < g (p (e 1)) := by
    obtain ⟨x, hx01, hx23⟩ := hc
    have hxfg : f x = g x := by
      rw [openSegment_eq_image_lineMap] at hx23
      obtain ⟨u, hu, rfl⟩ := hx23
      rw [f.apply_lineMap, g.apply_lineMap, hf 2 (by decide), hg 2 (by decide),
        hf 3 (by decide), hg 3 (by decide)]
    rw [openSegment_eq_image_lineMap] at hx01
    obtain ⟨t, ht, rfl⟩ := hx01
    rw [f.apply_lineMap, g.apply_lineMap, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module, hf 1 (by decide), hg 0 (by decide)] at hxfg
    have hleft : 0 < (1-t) * (f (p (e 0)) - h (e 0)) :=
      mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hf0)
    by_contra! hle
    have hright : 0 ≤ t * (h (e 1) - g (p (e 1))) :=
      mul_nonneg ht.1.le (sub_nonneg.mpr hle)
    simp only [smul_eq_mul] at hxfg
    nlinarith only [hxfg, hleft, hright]
  let C := range q \ {q 2}
  let D := range q \ {q 3}
  obtain ⟨V,hV,hflip,he⟩ := flip_crossing_diagonal (finite_range p) hgp T.property q hq hqsub hc hA hB
  let U : Mesh (range p) := ⟨V,hV⟩
  have hU : U.val = (T.val \ {A,B}) ∪ {C,D} := he
  have hC : C ∈ U.val := by rw [hU]; exact Or.inr (Or.inl rfl)
  have lower_on_new_face (W : Set Point) (hW : W ∈ U.val) (hWq : W ⊆ range q) :
      ∀ x ∈ convexHull ℝ W,
        meshHeight p hp hgp h U x ≤ f x ∧ meshHeight p hp hgp h U x ≤ g x := by
    obtain ⟨k,hks,hk⟩ := mesh_face_plane p hp hgp h U hW
    have fbound (x : Point) (hx : x ∈ W) : k x ≤ f x := by
      obtain ⟨i,rfl⟩ := hWq hx
      rw [show k (q i) = h (e i) from hks (e i) hx]
      by_cases hi : i = 0
      · subst i; exact hf0.le
      · exact (hf i hi).ge
    have gbound (x : Point) (hx : x ∈ W) : k x ≤ g x := by
      obtain ⟨i,rfl⟩ := hWq hx
      rw [show k (q i) = h (e i) from hks (e i) hx]
      by_cases hi : i = 1
      · subst i; exact hg1.le
      · exact (hg i hi).ge
    intro x hx
    rw [hk hx]
    exact ⟨affine_le_on_hull k f fbound x hx,affine_le_on_hull k g gbound x hx⟩
  have strict_diag_bounds (x : Point) (hnew : x ∈ openSegment ℝ (q 0) (q 1)) :
      meshHeight p hp hgp h U x < f x ∧ meshHeight p hp hgp h U x < g x := by
    have new_in (i : Fin 4) (hi : i ≠ 2) : q i ∈ C :=
      ⟨mem_range_self i, fun he => hi (hq he)⟩
    have hxC : x ∈ convexHull ℝ C :=
      (convex_convexHull ℝ C).segment_subset
        (subset_convexHull ℝ C (new_in 0 (by decide)))
        (subset_convexHull ℝ C (new_in 1 (by decide)))
        (openSegment_subset_segment _ _ _ hnew)
    obtain ⟨k,hks,hk⟩ := mesh_face_plane p hp hgp h U hC
    have hk0 : k (q 0) = h (e 0) := hks _ (new_in 0 (by decide))
    have hk1 : k (q 1) = h (e 1) := hks _ (new_in 1 (by decide))
    have lower : k x < f x ∧ k x < g x := by
      change x ∈ openSegment ℝ (q 0) (q 1) at hnew
      rw [openSegment_eq_image_lineMap] at hnew
      obtain ⟨t,ht,rfl⟩ := hnew
      constructor
      · rw [k.apply_lineMap, f.apply_lineMap, AffineMap.lineMap_apply_module,
          AffineMap.lineMap_apply_module, hk0, hk1]
        change (1-t) * h (e 0) + t * h (e 1) < (1-t) * f (p (e 0)) + t * f (p (e 1))
        rw [hf 1 (by decide)]
        exact add_lt_add_left (mul_lt_mul_of_pos_left hf0 (sub_pos.mpr ht.2)) _
      · rw [k.apply_lineMap, g.apply_lineMap, AffineMap.lineMap_apply_module,
          AffineMap.lineMap_apply_module, hk0, hk1]
        change (1-t) * h (e 0) + t * h (e 1) < (1-t) * g (p (e 0)) + t * g (p (e 1))
        rw [hg 0 (by decide)]
        exact add_lt_add_right (mul_lt_mul_of_pos_left hg1 ht.1) _
    rw [hk hxC]
    exact lower
  have hcover : convexHull ℝ (range q) = convexHull ℝ A ∪ convexHull ℝ B :=
    hull_covered_by_diagonal_triangles q hq hc
  have hind : AffineIndependent ℝ (fun i : Fin 3 => q i.succ) := by
    have hRange : range (fun i : Fin 3 => q i.succ) = A := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨mem_range_self _, fun he => Fin.succ_ne_zero i (hq he)⟩
      · rintro ⟨⟨i,rfl⟩,hi⟩
        exact Fin.cases (fun h => (h rfl).elim) (fun j _ => ⟨j,rfl⟩) i hi
    let embed : Fin 3 ↪ A :=
      ⟨fun i => ⟨q i.succ,hRange ▸ mem_range_self i⟩,
        fun i j hij => Fin.succ_injective 3 (hq (congrArg Subtype.val hij))⟩
    exact (hgp A (T.property.1 A hA).1 (T.property.1 A hA).2).comp_embedding embed
  have interpolate (M : Mesh (range p)) {W : Set Point} (hW : W ∈ M.val)
      (hsub : W ⊆ range q) {x : Point} (hx : x ∈ convexHull ℝ W) :
      ∃ w : Fin 4 → ℝ, represents q x w ∧
        meshHeight p hp hgp h M x = ∑ i, w i * h (e i) := by
    classical
    let vertices := Finset.univ.filter (fun i : Fin 4 => q i ∈ W)
    have hvertices : q '' (vertices : Set (Fin 4)) = W := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨i,hi,rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · intro y hy
        obtain ⟨i,rfl⟩ := hsub hy
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
    obtain ⟨w,hw,hs⟩ := weights_from_supported_hull q hq vertices (hvertices.symm ▸ hx)
    obtain ⟨k,hks,hk⟩ := mesh_face_plane p hp hgp h M hW
    refine ⟨w,hw,?_⟩
    rw [hk hx,affine_map_respects_weights q k hw]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ vertices
    · exact congrArg (w i * ·) (hks (e i) (Finset.mem_filter.mp hi).2)
    · rw [hs i hi,zero_mul,zero_mul]
  have boundary_agreement (W : Set Point) (hW : W ∈ U.val) (hWq : W ⊆ range q)
      {x : Point} (hxW : x ∈ convexHull ℝ W)
      (hx : x ∉ interior (convexHull ℝ (range q))) :
      meshHeight p hp hgp h U x = meshHeight p hp hgp h T x := by
    obtain ⟨v,hv,hvheight⟩ := interpolate U hW hWq hxW
    have hxQ := convexHull_mono hWq hxW
    rw [hcover] at hxQ
    have compare (S : Set Point) (hS : S ∈ T.val) (hSq : S ⊆ range q)
        (hxS : x ∈ convexHull ℝ S) :
        meshHeight p hp hgp h U x = meshHeight p hp hgp h T x := by
      obtain ⟨w,hw,hwheight⟩ := interpolate T hS hSq hxS
      rw [hvheight,hwheight,unique_quad_boundary_weights q hind hc hx hv hw]
    exact hxQ.elim (compare A hA Set.sdiff_subset) (compare B hB Set.sdiff_subset)
  have equal_outside (x : Point) (hx : x ∉ interior (convexHull ℝ (range q))) :
      meshHeight p hp hgp h U x = meshHeight p hp hgp h T x := by
    by_cases hxH : x ∈ convexHull ℝ (range p)
    · obtain ⟨W,hW,hxW⟩ := U.property.2.2.1 x hxH
      have hmem : W ∈ (T.val \ {A,B}) ∪ {C,D} := hU ▸ hW
      rcases hmem with hret | hnew
      · exact (meshes_agree_on_common_face p hp hgp h T U hret.1 hW hxW).symm
      · have hWq : W ⊆ range q := by
          rcases (show W = C ∨ W = D from hnew) with rfl | rfl <;> exact Set.sdiff_subset
        exact boundary_agreement W hW hWq hxW hx
    · simp [meshHeight,hxH]

  have strict_inside (x : Point) (hx : x ∈ interior (convexHull ℝ (range q))) :
      meshHeight p hp hgp h U x < meshHeight p hp hgp h T x := by
    have hcross := hc
    obtain ⟨z,hz01,_⟩ := hcross
    have hzstrict := strict_diag_bounds z hz01
    have hline := AffineMap.lineMap_apply_one (k := ℝ) z x
    obtain ⟨t, ht, hy⟩ := AffineMap.lineMap_continuous.tendsto' _ _ hline |>.eventually_mem
      (isOpen_interior.mem_nhds hx) |>.exists_gt
    let y := AffineMap.lineMap z x t
    have hyint : y ∈ interior (convexHull ℝ (range q)) := hy
    have hyh := convexHull_mono hqsub (interior_subset hyint)
    obtain ⟨W,hW,hyW⟩ := U.property.2.2.1 y hyh
    have hWnew : W = C ∨ W = D := by
      have hm : W ∈ (T.val \ {A,B}) ∪ {C,D} := hU ▸ hW
      rcases hm with hm | hm
      · exfalso
        classical
        have avoid := triangle_avoids_other_patch_interior (finite_range p) hgp T.property hm.1 {A,B}
          (by
            intro E hE
            rcases Finset.mem_insert.mp hE with he | he
            · subst E
              exact ⟨hA,fun eq => hm.2 (Or.inl eq)⟩
            · have eq := Finset.mem_singleton.mp he
              subst E
              exact ⟨hB,fun eq => hm.2 (Or.inr eq)⟩)
        have hy' : y ∈ interior (⋃ E ∈ ({A,B} : Finset (Set Point)), convexHull ℝ E) := by
          rw [hull_covered_by_diagonal_triangles q hq hc] at hyint
          simpa only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton] using hyint
        exact Set.disjoint_left.mp avoid hyW hy'
      · exact hm
    have hzW : z ∈ convexHull ℝ W := by
      have hz'i (i : Fin 4) (hi2 : i ≠ 2) (hi3 : i ≠ 3) : q i ∈ W := by
        rcases hWnew with rfl | rfl
        · exact ⟨mem_range_self i,fun e => hi2 (hq e)⟩
        · exact ⟨mem_range_self i,fun e => hi3 (hq e)⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (hz'i 0 (by decide) (by decide)))
        (subset_convexHull ℝ _ (hz'i 1 (by decide) (by decide)))
        (openSegment_subset_segment _ _ _ hz01)
    have hxzy : x ∈ openSegment ℝ z y := by
      nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) z x, ← image_openSegment]
      exact ⟨1,Ioo_subset_openSegment ⟨zero_lt_one,ht⟩,hline⟩
    have hxW : x ∈ convexHull ℝ W := (convex_convexHull ℝ _).segment_subset hzW hyW
      (openSegment_subset_segment _ _ _ hxzy)
    have hWq : W ⊆ range q := by
      rcases hWnew with rfl | rfl <;> exact Set.sdiff_subset
    obtain ⟨k,_,hk⟩ := mesh_face_plane p hp hgp h U hW
    have hky := lower_on_new_face W hW hWq y hyW
    rw [hk hzW] at hzstrict
    rw [hk hyW] at hky
    have below (a : Point →ᵃ[ℝ] ℝ) (hza : k z < a z) (hya : k y ≤ a y) :
        k x < a x := by
      rw [openSegment_eq_image_lineMap] at hxzy
      obtain ⟨s,hs,hxs⟩ := hxzy
      rw [← hxs, k.apply_lineMap, a.apply_lineMap, AffineMap.lineMap_apply_module,
        AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hza (sub_pos.mpr hs.2))
        (mul_le_mul_of_nonneg_left hya hs.1.le)
    have hQ := convexHull_mono hWq hxW
    rw [hull_covered_by_diagonal_triangles q hq hc] at hQ
    rw [hk hxW]
    rcases hQ with hxA | hxB
    · exact (below f hzstrict.1 hky.1).trans_eq (hTf hxA).symm
    · exact (below g hzstrict.2 hky.2).trans_eq (hTg hxB).symm

  refine ⟨U,hflip,hU,?_,?_⟩
  · intro x
    by_cases hx : x ∈ interior (convexHull ℝ (range q))
    · exact (strict_inside x hx).le
    · exact (equal_outside x hx).le
  · intro x
    exact ⟨fun hlt => by
      by_contra hn
      exact hlt.ne (equal_outside x hn),strict_inside x⟩
end D5.S3.Geometry.PlanarTriangulation
