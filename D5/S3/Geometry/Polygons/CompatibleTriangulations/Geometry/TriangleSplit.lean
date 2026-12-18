/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/TriangleSplit
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Triangle split for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.EdgeCrossing

namespace CompatibleTriangulations

open Set

private theorem triangle_cyclic (a b c : CTPoint) :
    convexHull ℝ ({a,b,c} : Set CTPoint) = convexHull ℝ ({b,c,a} : Set CTPoint) := by
  congr 1
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- A convex combination is in the subtriangle opposite a coordinate whose
ratio to the splitting point's positive coordinate is minimal. -/
private theorem in_split_of_min_ratio (a b c p x : CTPoint)
    (u v w U V W : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hs : u + v + w = 1) (hS : U + V + W = 1) (hw : 0 ≤ w)
    (hp : U • a + V • b + W • c = p)
    (hx : u • a + v • b + w • c = x)
    (hwu : w / W ≤ u / U) (hwv : w / W ≤ v / V) :
    x ∈ convexHull ℝ ({a,b,p} : Set CTPoint) := by
  let t := w / W
  have htW : t * W = w := div_mul_cancel₀ _ hW.ne'
  have ht : 0 ≤ t := div_nonneg hw hW.le
  have htU : t * U ≤ u := (le_div_iff₀ hU).mp hwu
  have htV : t * V ≤ v := (le_div_iff₀ hV).mp hwv
  refine (inTriangle_iff_barycentric a b p x).mpr
    ⟨u - t*U,v - t*V,t,sub_nonneg.mpr htU,sub_nonneg.mpr htV,ht,?_,?_⟩
  · have hmul := congrArg (t * ·) hS
    nlinarith [htW]
  · calc
      (u - t*U) • a + (v - t*V) • b + t • p
          = u • a + v • b + w • c := by
            rw [← hp, smul_add, smul_add, smul_smul, smul_smul, smul_smul, htW]
            rw [sub_smul, sub_smul]
            abel
      _ = x := hx

theorem triangle_subdivide (a b c p : CTPoint) (U V W : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hs : U + V + W = 1)
    (hp : U • a + V • b + W • c = p) :
    convexHull ℝ ({a,b,c} : Set CTPoint) =
      convexHull ℝ ({a,b,p} : Set CTPoint) ∪
      convexHull ℝ ({b,c,p} : Set CTPoint) ∪ convexHull ℝ ({c,a,p} : Set CTPoint) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨u,v,w,hu,hv,hw,hs',hx'⟩ := (inTriangle_iff_barycentric _ _ _ _).mp hx
    have hp' : V • b + W • c + U • a = p := by convert hp using 1; abel
    have hp'' : W • c + U • a + V • b = p := by convert hp using 1; abel
    have hx'' : v • b + w • c + u • a = x := by convert hx' using 1; abel
    have hx''' : w • c + u • a + v • b = x := by convert hx' using 1; abel
    simp only [mem_union]
    by_cases hwu : w/W ≤ u/U
    · by_cases hwv : w/W ≤ v/V
      · exact Or.inl (Or.inl (in_split_of_min_ratio _ _ _ _ _ _ _ _ _ _ _
          hU hV hW hs' hs hw hp hx' hwu hwv))
      · exact Or.inr (in_split_of_min_ratio _ _ _ _ _ _ _ _ _ _ _
          hW hU hV (by linarith) (by linarith) hv hp'' hx''' (le_of_not_ge hwv)
          ((le_of_not_ge hwv).trans hwu))
    · by_cases huv : u/U ≤ v/V
      · exact Or.inl (Or.inr (in_split_of_min_ratio _ _ _ _ _ _ _ _ _ _ _
          hV hW hU (by linarith) (by linarith) hu hp' hx'' huv (le_of_not_ge hwu)))
      · exact Or.inr (in_split_of_min_ratio _ _ _ _ _ _ _ _ _ _ _
          hW hU hV (by linarith) (by linarith) hv hp'' hx'''
          ((le_of_not_ge huv).trans (le_of_not_ge hwu)) (le_of_not_ge huv))
  · have hpa : p ∈ convexHull ℝ ({a,b,c} : Set CTPoint) :=
      (inTriangle_iff_barycentric _ _ _ _).mpr ⟨U,V,W,hU.le,hV.le,hW.le,hs,hp⟩
    have hsub (d e : CTPoint) (hd : d ∈ ({a,b,c} : Set CTPoint))
        (he : e ∈ ({a,b,c} : Set CTPoint)) :
        convexHull ℝ ({d,e,p} : Set CTPoint) ⊆ convexHull ℝ ({a,b,c} : Set CTPoint) := by
      apply convexHull_min _ (convex_convexHull _ _)
      intro y hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact subset_convexHull _ _ hd
      · exact subset_convexHull _ _ he
      · exact hpa
    exact union_subset (union_subset (hsub a b (by simp) (by simp))
      (hsub b c (by simp) (by simp))) (hsub c a (by simp) (by simp))

end CompatibleTriangulations
