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

/-- The prescribed exchange weakly lowers the mesh height on the hull and strictly lowers it along the open replacement diagonal. -/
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
      (∀ x ∈ convexHull ℝ (range p), meshHeight p hp hgp h U x ≤ meshHeight p hp hgp h T x) ∧
      ∀ x ∈ openSegment ℝ (p (e 0)) (p (e 1)),
        meshHeight p hp hgp h U x < meshHeight p hp hgp h T x := by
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
  refine ⟨U,hflip,hU,?_,?_⟩
  · intro x hx
    obtain ⟨W,hW,hxW⟩ := U.property.2.2.1 x hx
    have hmem : W ∈ (T.val \ {A,B}) ∪ {C,D} := hU ▸ hW
    rcases hmem with hret | hnew
    · exact (meshes_agree_on_common_face p hp hgp h T U hret.1 hW hxW).ge
    · have hsub : W ⊆ range q := by
        rcases (show W = C ∨ W = D from hnew) with rfl | rfl <;> exact Set.sdiff_subset
      have hWle := lower_on_new_face W hW hsub x hxW
      have hQ := convexHull_mono hsub hxW
      rw [hull_covered_by_diagonal_triangles q hq hc] at hQ
      rcases hQ with hxA | hxB
      · exact hWle.1.trans_eq (hTf hxA).symm
      · exact hWle.2.trans_eq (hTg hxB).symm
  · intro x hnew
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
    have hQ := convexHull_mono (show C ⊆ range q from Set.sdiff_subset) hxC
    rw [hull_covered_by_diagonal_triangles q hq hc] at hQ
    rw [hk hxC]
    rcases hQ with hxA | hxB
    · exact lower.1.trans_eq (hTf hxA).symm
    · exact lower.2.trans_eq (hTg hxB).symm

end D5.S3.Geometry.PlanarTriangulation
