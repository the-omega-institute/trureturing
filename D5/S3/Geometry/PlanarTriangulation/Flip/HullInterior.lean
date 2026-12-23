/- GID: D5/S3/Geometry/PlanarTriangulation/Flip/HullInterior
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal hull interior lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Flip.AffineCircuit

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

theorem triangle_full_dimensional {P A : Set Point}
    (hgp : GeneralPosition P) (hsub : A ⊆ P) (hc : A.ncard = 3) :
    (interior (convexHull ℝ A)).Nonempty := by
  classical
  have ha : A.Finite := finite_of_ncard_ne_zero (by rw [hc]; decide)
  let _ := ha.fintype
  have hAI := hgp A hsub hc
  have ht := hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simpa [Point,Module.finrank_fintype_fun_eq_card] using hc)
  rw [Subtype.range_coe] at ht
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr ht

theorem small_hull_has_empty_interior {A : Set Point}
    (hA : A.Finite) (hc : A.ncard ≤ 2) : interior (convexHull ℝ A) = ∅ := by
  by_contra! hn
  have ht := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hn
  have le : A.encard ≤ Module.finrank ℝ Point := by
    rw [← hA.cast_ncard_eq]
    simpa [Point, Module.finrank_fintype_fun_eq_card] using
      (by exact_mod_cast hc : (A.ncard : ℕ∞) ≤ 2)
  exact affineSpan_image_ne_top_of_encard_le_finrank ℝ hA le id (by simpa [Set.image_id] using ht)

theorem face_intersection_empty_interior {P A B : Set Point} {T : Set (Set Point)}
    (hP : P.Finite) (hT : FullMesh P T) (hA : A ∈ T) (hB : B ∈ T) (hne : A ≠ B) :
    interior (convexHull ℝ A ∩ convexHull ℝ B) = ∅ := by
  obtain ⟨has,hac⟩ := hT.1 A hA
  obtain ⟨hbs,hbc⟩ := hT.1 B hB
  have ha := hP.subset has
  have hb := hP.subset hbs
  have hc : (A ∩ B).ncard ≤ 2 := by
    have hl := ncard_inter_le_ncard_left A B ha
    by_contra! hn
    have hca : A ∩ B = A := eq_of_subset_of_ncard_le inter_subset_left (by omega) ha
    have hcb : A ∩ B = B := eq_of_subset_of_ncard_le inter_subset_right (by omega) hb
    exact hne (hca.symm.trans hcb)
  rw [hT.2.2.2 A hA B hB]
  exact small_hull_has_empty_interior (ha.inter_of_left B) hc

/-- A triangle distinct from each of a finite collection of other mesh
    triangles does not meet the interior of their union. -/
theorem triangle_avoids_other_patch_interior {P A : Set Point}
    {T : Set (Set Point)} (hP : P.Finite) (hgp : GeneralPosition P)
    (hT : FullMesh P T) (hA : A ∈ T) (patch : Finset (Set Point))
    (hp : ∀ B ∈ patch, B ∈ T ∧ A ≠ B) :
    Disjoint (convexHull ℝ A) (interior (⋃ B ∈ patch, convexHull ℝ B)) := by
  classical
  let Q := ⋃ B ∈ patch, convexHull ℝ B
  let H := convexHull ℝ A
  have hh : (interior H).Nonempty := triangle_full_dimensional hgp (hT.1 A hA).1 (hT.1 A hA).2
  have closed (B : Set Point) (hB : B ∈ T) : IsClosed (convexHull ℝ B) :=
    (hP.subset (hT.1 B hB).1).isClosed_convexHull (𝕜 := ℝ)
  have hClosure : closure (interior H) = H := by
    rw [(convex_convexHull ℝ A).closure_interior_eq_closure_of_nonempty_interior hh,
      (closed A hA).closure_eq]
  have hd (B : Set Point) (hB : B ∈ patch) :
      IsNowhereDense (H ∩ convexHull ℝ B) :=
    ((closed A hA).inter (closed B (hp B hB).1)).isNowhereDense_iff.mpr
      (face_intersection_empty_interior hP hT hA (hp B hB).1 (hp B hB).2)
  have hnd : IsNowhereDense (H ∩ Q) := by
    simp only [Q, inter_iUnion]
    exact IsNowhereDense.biUnion hd
  have hzero : interior (H ∩ Q) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx =>
      (show x ∉ (∅ : Set Point) from by simp) (hnd ▸ interior_mono subset_closure hx)
  refine disjoint_left.mpr ?_
  intro x hx hy
  have hx' : x ∈ closure (interior H) := by rw [hClosure]; exact hx
  obtain ⟨y,hyQ,hyH⟩ := mem_closure_iff.mp hx' _ isOpen_interior hy
  have hy' : y ∈ interior (H ∩ Q) := by rw [interior_inter]; exact ⟨hyH,hyQ⟩
  rw [hzero] at hy'
  exact hy'

end D5.S3.Geometry.PlanarTriangulation
