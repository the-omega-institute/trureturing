/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/FlipOutsideBase
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Flip outside base for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshFlipBoundary

namespace CompatibleTriangulations

open Set

private theorem det_neg_flip (a b x : CTPoint) : ctDet b a x = -ctDet a b x := by
  unfold ctDet
  ring

theorem triangle_meets_external_base_only_at_vertex (a b c d : CTPoint)
    (u v : CTPoint) (ha : ctDet u v a = 0) (hb : ctDet u v b = 0)
    (h₁ : 0 < ctDet u v c) (h₂ : 0 < ctDet u v d) :
    convexHull ℝ ({b,c,d} : Set CTPoint) ∩ segment ℝ a b = {b} := by
  apply Subset.antisymm
  · rintro x ⟨htri,hseg⟩
    have hx : ctDet u v x = 0 := by
      obtain ⟨w,t,_,_,hs,rfl⟩ := hseg
      have he : w = 1-t := by linarith
      subst w
      change ReflexivityWalk.turn66 u v (ReflexivityWalk.betweenPoint a b t) = 0
      rw [ReflexivityWalk.turn_between]
      change (1-t)*ctDet u v a + t*ctDet u v b = 0
      rw [ha,hb,mul_zero,mul_zero,add_zero]
    have nonneg : ∀ y ∈ ({b,c,d} : Set CTPoint), 0 ≤ ctDet u v y := by
      intro y hy
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hb.ge
      · exact h₁.le
      · exact h₂.le
    have hcut : ({b,c,d} : Set CTPoint) ∩ {y | ctDet u v y = 0} = {b} := by
      ext y
      constructor
      · rintro ⟨hy,hz⟩
        change ctDet u v y = 0 at hz
        simp only [mem_insert_iff,mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact rfl
        · exact (h₁.ne' hz).elim
        · exact (h₂.ne' hz).elim
      · rintro (rfl : y = b)
        exact ⟨by simp,hb⟩
    have h : x ∈ convexHull ℝ ({b,c,d} : Set CTPoint) ∩ {y | ctDet u v y = 0} :=
      ⟨htri,hx⟩
    rwa [convexHull_inter_determinant_line _ _ _ nonneg, hcut, convexHull_singleton] at h
  · rintro _ (rfl : _ = b)
    exact ⟨subset_convexHull _ _ (by simp),right_mem_segment ℝ a _⟩

theorem triangle_meets_crossing_quad_side_only_at_vertex (a b c d : CTPoint)
    (hc : ctDet a b c ≠ 0)
    (h : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty) :
    convexHull ℝ ({b,c,d} : Set CTPoint) ∩ segment ℝ a b = {b} := by
  obtain ⟨r,hr,he⟩ := same_side_of_crossing_diagonals a b c d h
  rcases lt_or_gt_of_ne hc with hc | hc
  · have hd : ctDet a b d < 0 := by
      apply lt_of_not_ge
      intro hn
      rw [he] at hc
      exact hc.not_ge (mul_nonneg hr.le hn)
    have hb₁ : 0 < ctDet b a c := by rw [det_neg_flip]; exact neg_pos.mpr hc
    have hb₂ : 0 < ctDet b a d := by rw [det_neg_flip]; exact neg_pos.mpr hd
    exact triangle_meets_external_base_only_at_vertex a b c d b a
      (by rw [det_neg_flip]; simp [ctDet]) (by simp [ctDet]) hb₁ hb₂
  · have hd : 0 < ctDet a b d := by
      apply pos_of_mul_pos_right _ hr.le
      rwa [← he]
    exact triangle_meets_external_base_only_at_vertex a b c d a b
      (by simp [ctDet]) (by unfold ctDet; ring) hc hd

end CompatibleTriangulations
