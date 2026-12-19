/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/SubdivisionPair
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Subdivision pair for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshFlip
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.TriangleSplit

namespace CompatibleTriangulations

open Set

theorem det_subdivision (a b c x : CTPoint) (u v w : ℝ)
    (h : u + v + w = 1) (e : u • a + v • b + w • c = x) :
    ctDet a b x = w * ctDet a b c ∧
    ctDet b c x = u * ctDet a b c ∧ ctDet c a x = v * ctDet a b c := by
  subst x
  have hw : w = 1 - u - v := by linarith
  subst w
  have fst (r : ℝ) (p : CTPoint) : (r • p).1 = r * p.1 := rfl
  have snd (r : ℝ) (p : CTPoint) : (r • p).2 = r * p.2 := rfl
  simp only [ctDet, Prod.fst_add, Prod.snd_add, fst, snd]
  constructor
  · ring
  constructor <;> ring

private theorem det_reverse_last (a b c : CTPoint) : ctDet a c b = -ctDet a b c := by
  unfold ctDet
  ring

theorem subdivision_pair_intersection (a b c x : CTPoint) (u v w : ℝ)
    (hu : 0 < u) (hw : 0 < w)
    (h : u + v + w = 1) (e : u • a + v • b + w • c = x)
    (hn : ctDet a b c ≠ 0) :
    convexHull ℝ ({a,b,x} : Set CTPoint) ∩ convexHull ℝ ({b,c,x} : Set CTPoint) =
      segment ℝ b x := by
  obtain ⟨hab, hbc, _⟩ := det_subdivision a b c x u v w h e
  have s₁ : ctDet b x a = w * ctDet a b c := by
    exact (ctDet_pos_cyclic a b x).trans hab
  have s₂ : ctDet b x c = -(u * ctDet a b c) := by
    rw [det_reverse_last b c x, hbc]
  have hs : ctDet b x a * ctDet b x c < 0 := by
    rw [s₁,s₂]
    have he : (w * ctDet a b c) * -(u * ctDet a b c) =
        -(w*u * (ctDet a b c)^2) := by ring
    rw [he]
    exact neg_lt_zero.mpr (mul_pos (mul_pos hw hu) (sq_pos_of_ne_zero hn))
  have h₁ : ({a,b,x} : Set CTPoint) = {b,x,a} := by
    ext y
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  have h₂ : ({b,c,x} : Set CTPoint) = {b,x,c} := by
    ext y
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  rw [h₁,h₂]
  exact triangles_intersect_in_shared_segment b x a c hs

end CompatibleTriangulations
