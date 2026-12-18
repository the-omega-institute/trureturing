/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/TriangleHalfplanes
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Triangle halfplanes for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SharedEdge

namespace CompatibleTriangulations

open Set

private theorem determinant_affine (a b x y : CTPoint)
    (u v : ℝ) (huv : u + v = 1) :
      ctDet a b (u • x + v • y) = u * ctDet a b x + v * ctDet a b y := by
  have hv' : v = 1 - u := by linarith
  subst v
  unfold ctDet
  rw [show ((u • x + (1-u) • y : CTPoint)).1 = u*x.1+(1-u)*y.1 from rfl,
      show ((u • x + (1-u) • y : CTPoint)).2 = u*x.2+(1-u)*y.2 from rfl]
  ring


private theorem determinant_halfplane_convex (a b : CTPoint) :
    Convex ℝ {x : CTPoint | 0 ≤ ctDet a b x} := by
  intro x hx y hy u v hu hv huv
  change 0 ≤ ctDet a b x at hx
  change 0 ≤ ctDet a b y at hy
  change 0 ≤ ctDet a b (u • x + v • y)
  rw [determinant_affine _ _ _ _ _ _ huv]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

theorem ctArea_nonnegative_halfplane {I : Type}
    (p : I → CTPoint) (S : Set I) (a b : CTPoint)
    (h : ∀ i ∈ S, 0 ≤ ctDet a b (p i)) :
    ∀ x ∈ ctArea p S, 0 ≤ ctDet a b x := by
  apply convexHull_min _ (determinant_halfplane_convex a b)
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

private theorem determinant_halfplane_strict_convex (a b : CTPoint) :
    Convex ℝ {x : CTPoint | 0 < ctDet a b x} := by
  intro x hx y hy u v hu hv huv
  change 0 < ctDet a b x at hx
  change 0 < ctDet a b y at hy
  change 0 < ctDet a b (u • x + v • y)
  rw [determinant_affine _ _ _ _ _ _ huv]
  rcases lt_or_eq_of_le hu with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hv hy.le)
  · have hb : v = 1 := by linarith
    simpa [h.symm, hb] using hy

theorem ctArea_positive_halfplane {I : Type}
    (p : I → CTPoint) (S : Set I) (a b : CTPoint)
    (h : ∀ i ∈ S, 0 < ctDet a b (p i)) :
    ∀ x ∈ ctArea p S, 0 < ctDet a b x := by
  apply convexHull_min _ (determinant_halfplane_strict_convex a b)
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

theorem ctArea_disjoint_of_separating_edge {I : Type}
    (p : I → CTPoint) (S T : Set I) (a b : CTPoint)
    (hs : ∀ i ∈ S, 0 ≤ ctDet a b (p i))
    (ht : ∀ i ∈ T, 0 < ctDet b a (p i)) :
    Disjoint (ctArea p S) (ctArea p T) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hp := ctArea_nonnegative_halfplane p S a b hs x hx
  have hn := ctArea_positive_halfplane p T b a ht x hy
  have hr : ctDet b a x = -ctDet a b x := by
    unfold ctDet
    ring
  linarith

end CompatibleTriangulations
