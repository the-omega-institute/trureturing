/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/SupportingLine
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Supporting line for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshPair

namespace CompatibleTriangulations

open Set
open scoped BigOperators

private def detLinear (a b : CTPoint) : CTPoint →ₗ[ℝ] ℝ where
  toFun x := (b.1-a.1)*x.2 - (b.2-a.2)*x.1
  map_add' x y := by
    change (b.1-a.1)*(x.2+y.2) - (b.2-a.2)*(x.1+y.1) =
      (b.1-a.1)*x.2 - (b.2-a.2)*x.1 + ((b.1-a.1)*y.2 - (b.2-a.2)*y.1)
    ring
  map_smul' t x := by
    change (b.1-a.1)*(t*x.2) - (b.2-a.2)*(t*x.1) =
      t*((b.1-a.1)*x.2 - (b.2-a.2)*x.1)
    ring

private theorem det_linear_eq (a b x : CTPoint) :
    ctDet a b x = detLinear a b x - detLinear a b a := by
  unfold ctDet
  change (b.1-a.1)*(x.2-a.2) - (b.2-a.2)*(x.1-a.1) =
    (b.1-a.1)*x.2 - (b.2-a.2)*x.1 - ((b.1-a.1)*a.2 - (b.2-a.2)*a.1)
  ring

theorem convexHull_inter_determinant_line (a b : CTPoint) (S : Set CTPoint)
    (hs : ∀ y ∈ S, 0 ≤ ctDet a b y) :
    convexHull ℝ S ∩ {x | ctDet a b x = 0} =
      convexHull ℝ (S ∩ {x | ctDet a b x = 0}) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hzero⟩
    obtain ⟨J, hJ, w, y, hw, hsum, hy, hxy⟩ := mem_convexHull_iff_exists_fintype.mp hx
    let := hJ
    have hwz : ∑ i, w i * ctDet a b (y i) = 0 := by
      simp only [det_linear_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      change ctDet a b x = 0 at hzero
      have he := congrArg (detLinear a b) hxy
      simp only [map_sum, map_smul, smul_eq_mul] at he
      rw [he, ← det_linear_eq]
      exact hzero
    have hterms (i : J) : w i = 0 ∨ ctDet a b (y i) = 0 := by
      apply mul_eq_zero.mp
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (hs _ (hy j)))).mp
        hwz i (Finset.mem_univ i)
    let t := Finset.univ.filter (fun i : J => w i ≠ 0)
    let z : t → CTPoint := fun i => y i
    let v : t → ℝ := fun i => w i
    have hsumt : ∑ i ∈ t, w i = 1 := by
      rw [Finset.sum_filter_of_ne]
      · exact hsum
      · exact fun _ _ hi => hi
    have hxyt : ∑ i ∈ t, w i • y i = x := by
      rw [Finset.sum_filter_of_ne]
      · exact hxy
      · intro i _ hi hwi
        exact hi (by rw [hwi, zero_smul])
    apply mem_convexHull_of_exists_fintype v z (fun i => hw i) _ _ _
    · rwa [Finset.sum_coe_sort t]
    · intro i
      exact ⟨hy i, (hterms i).resolve_left (Finset.mem_filter.mp i.property).2⟩
    · change (∑ i : t, w (i : J) • y (i : J)) = x
      exact (Finset.sum_coe_sort t (fun i : J => w i • y i)).trans hxyt
  · intro x hx
    refine ⟨convexHull_mono inter_subset_left hx, ?_⟩
    have hcv : Convex ℝ {x | ctDet a b x = 0} := by
      simp only [det_linear_eq, sub_eq_zero]
      exact (convex_singleton (detLinear a b a)).is_linear_preimage (detLinear a b).isLinear
    exact convexHull_min inter_subset_right hcv hx

end CompatibleTriangulations
