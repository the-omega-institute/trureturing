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

theorem mesh_face_plane {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (T : Mesh (range p))
    {A : Set Point} (hA : A ∈ T.val) :
    ∃ f : Point →ᵃ[ℝ] ℝ, (∀ i, p i ∈ A → f (p i) = h i) ∧
      EqOn (meshHeight p hp hgp h T) f (convexHull ℝ A) := by
  classical
  let S := univ.filter (fun i => p i ∈ A)
  have hpre : (S : Set ι) = p ⁻¹' A := by ext i; simp [S]
  have he : p '' (S : Set ι) = A :=
    hpre ▸ image_preimage_eq_of_subset (T.property.1 A hA).1
  have hs := (T.property.1 A hA).2
  rw [← he,ncard_image_of_injective _ hp,ncard_coe_finset] at hs
  have hi : AffineIndependent ℝ (fun i : S => p i) :=
    (affineIndepOn_iff_image (k := ℝ) hp.injOn).mpr
      (hgp _ (image_subset_range _ _) (by rw [he]; exact (T.property.1 A hA).2))
  obtain ⟨f,hf⟩ := exists_face_plane p h S hs hi
  have hin : indexedMesh p T S := by unfold indexedMesh; rwa [he]
  have hinterp := meshHeight_eq_face_plane p hp hgp h T S hin f hf
  rw [he] at hinterp
  exact ⟨f,fun i hi => hf i (mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hinterp⟩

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
  have hAf := (finite_range p).subset (T.property.1 A hA).1
  have he := le_antisymm
    (affine_le_on_hull hAf f g (fun x hx => (hv x hx).le) x hx)
    (affine_le_on_hull hAf g f (fun x hx => (hv x hx).ge) x hx)
  rw [hf hx,hg hx,he]

/-- Pointwise strict descent across an improving diagonal exchange. -/
theorem flip_lowers_interpolant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p)
    (hgp : GeneralPosition (range p)) (h : ι → ℝ) (T : Mesh (range p))
    (e : Fin 4 ↪ ι) (f g : Point →ᵃ[ℝ] ℝ)
    (hf : ∀ i ≠ 0, f (p (e i)) = h (e i)) (hg : ∀ i ≠ 1, g (p (e i)) = h (e i))
    (hf0 : h (e 0) < f (p (e 0))) (hg1 : h (e 1) < g (p (e 1)))
    (hc : (openSegment ℝ (p (e 0)) (p (e 1)) ∩ openSegment ℝ (p (e 2)) (p (e 3))).Nonempty)
    (hA : range (p ∘ e) \ {p (e 0)} ∈ T.val) (hB : range (p ∘ e) \ {p (e 1)} ∈ T.val)
    (hTf : EqOn (meshHeight p hp hgp h T) f (convexHull ℝ (range (p ∘ e) \ {p (e 0)})))
    (hTg : EqOn (meshHeight p hp hgp h T) g (convexHull ℝ (range (p ∘ e) \ {p (e 1)}))) :
    ∃ U : Mesh (range p), Flip T U ∧
      (∀ x ∈ convexHull ℝ (range p), meshHeight p hp hgp h U x ≤ meshHeight p hp hgp h T x) ∧
      ∃ x ∈ convexHull ℝ (range p), meshHeight p hp hgp h U x < meshHeight p hp hgp h T x := by
  let q : Fin 4 → Point := p ∘ e
  have hq : Function.Injective q := hp.comp e.injective
  have hqsub : range q ⊆ range p := by rintro _ ⟨i,rfl⟩; exact mem_range_self (e i)
  let A := range q \ {q 0}
  let B := range q \ {q 1}
  let C := range q \ {q 2}
  let D := range q \ {q 3}
  obtain ⟨V,hV,hflip,he⟩ := flip_crossing_diagonal (finite_range p) hgp T.property q hq hqsub hc hA hB
  let U : Mesh (range p) := ⟨V,hV⟩
  have hU : U.val = (T.val \ {A,B}) ∪ {C,D} := he
  have hC : C ∈ U.val := by rw [hU]; exact Or.inr (Or.inl rfl)
  have hD : D ∈ U.val := by rw [hU]; exact Or.inr (Or.inr rfl)
  have lower_on_new_face (W : Set Point) (hW : W ∈ U.val) (hWq : W ⊆ range q) :
      ∀ x ∈ convexHull ℝ W,
        meshHeight p hp hgp h U x ≤ f x ∧ meshHeight p hp hgp h U x ≤ g x := by
    obtain ⟨k,hks,hk⟩ := mesh_face_plane p hp hgp h U hW
    have hWf := (finite_range q).subset hWq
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
    exact ⟨affine_le_on_hull hWf k f fbound x hx,affine_le_on_hull hWf k g gbound x hx⟩
  refine ⟨U,Or.inl hflip,?_,?_⟩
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
  · obtain ⟨x,hnew,hold⟩ := hc
    have new_in (i : Fin 4) (hi : i ≠ 2) : q i ∈ C :=
      ⟨mem_range_self i,fun he => hi (hq he)⟩
    have old_in (i : Fin 4) (hi : i ≠ 0) : q i ∈ A :=
      ⟨mem_range_self i,fun he => hi (hq he)⟩
    have hxC : x ∈ convexHull ℝ C := by
      apply (convex_convexHull ℝ C).segment_subset
        (subset_convexHull ℝ C (new_in 0 (by decide)))
        (subset_convexHull ℝ C (new_in 1 (by decide)))
      exact openSegment_subset_segment _ _ _ hnew
    have hxA : x ∈ convexHull ℝ A := by
      apply (convex_convexHull ℝ A).segment_subset
        (subset_convexHull ℝ A (old_in 2 (by decide)))
        (subset_convexHull ℝ A (old_in 3 (by decide)))
      exact openSegment_subset_segment _ _ _ hold
    refine ⟨x,(convexHull_mono (Set.sdiff_subset.trans hqsub)) hxC,?_⟩
    obtain ⟨k,hks,hk⟩ := mesh_face_plane p hp hgp h U hC
    have hk0 : k (q 0) < f (q 0) := by rw [show k (q 0) = h (e 0) from hks _ (new_in 0 (by decide))]; exact hf0
    have hk1 : k (q 1) = f (q 1) :=
      (hks _ (new_in 1 (by decide))).trans (hf 1 (by decide)).symm
    rw [hk hxC,hTf hxA]
    change x ∈ openSegment ℝ (q 0) (q 1) at hnew
    rw [openSegment_eq_image_lineMap] at hnew
    obtain ⟨t,ht,rfl⟩ := hnew
    rw [k.apply_lineMap,f.apply_lineMap,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
    change (1-t) * k (q 0) + t * k (q 1) < (1-t) * f (q 0) + t * f (q 1)
    rw [hk1]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hk0 (sub_pos.mpr ht.2)) _

end D5.S3.Geometry.PlanarTriangulation
