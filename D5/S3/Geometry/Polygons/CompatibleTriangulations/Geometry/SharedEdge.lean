/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/SharedEdge
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Shared edge for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshRelabel

namespace CompatibleTriangulations

open Set

private theorem opposite_signs_force_zero {a b c : ℝ}
    (h : a * b < 0) (hc₁ : 0 ≤ c / a) (hc₂ : 0 ≤ c / b) : c = 0 := by
  rcases mul_neg_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hl := (le_div_iff_of_neg hb).mp hc₂
    have hr := (le_div_iff₀ ha).mp hc₁
    simp only [zero_mul] at hl hr
    exact le_antisymm hl hr
  · have hl := (le_div_iff_of_neg ha).mp hc₁
    have hr := (le_div_iff₀ hb).mp hc₂
    simp only [zero_mul] at hl hr
    exact le_antisymm hl hr

theorem triangles_intersect_in_shared_segment (a b c d : CTPoint)
    (h : ctDet a b c * ctDet a b d < 0) :
    convexHull ℝ ({a,b,c} : Set CTPoint) ∩ convexHull ℝ ({a,b,d} : Set CTPoint) =
      segment ℝ a b := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx₁,hx₂⟩
    have hn₁ : ctDet a b c ≠ 0 := fun he => by rw [he, zero_mul] at h; exact lt_irrefl _ h
    have hn₂ : ctDet a b d ≠ 0 := fun he => by rw [he, mul_zero] at h; exact lt_irrefl _ h
    have hw₁ := ((inTriangle_iff_oriented_sides a b c x hn₁).mp hx₁).2.2
    have hw₂ := ((inTriangle_iff_oriented_sides a b d x hn₂).mp hx₂).2.2
    have hz := opposite_signs_force_zero h hw₁ hw₂
    obtain ⟨u,v,w,hu,hv,hw,hs,hx⟩ := (inTriangle_iff_barycentric a b c x).mp hx₁
    have hwt : ctDet a b x = w * ctDet a b c := by
      subst x
      have hs' : w = 1 - u - v := by linarith
      rw [hs']
      have hf (k : ℝ) (z : CTPoint) :
          (k • z).1 = k * z.1 ∧ (k • z).2 = k * z.2 := ⟨rfl,rfl⟩
      simp only [ctDet, Prod.fst_add, Prod.snd_add, (hf _ _).1, (hf _ _).2]
      ring
    have hwz : w = 0 := (mul_eq_zero.mp (hwt.symm.trans hz)).resolve_right hn₁
    exact ⟨u,v,hu,hv, by simpa only [hwz, add_zero] using hs,
      by simpa only [hwz, zero_smul, add_zero] using hx⟩
  · intro x hx
    rw [← convexHull_pair] at hx
    have hs (z : CTPoint) : ({a,b} : Set CTPoint) ⊆ {a,b,z} := by
      intro y hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy ⊢
      exact hy.elim Or.inl (fun h => Or.inr (Or.inl h))
    exact ⟨convexHull_mono (hs c) hx, convexHull_mono (hs d) hx⟩

end CompatibleTriangulations
