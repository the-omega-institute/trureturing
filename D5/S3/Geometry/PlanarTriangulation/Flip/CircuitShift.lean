/- GID: D5/S3/Geometry/PlanarTriangulation/Flip/CircuitShift
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal circuit shift lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Flip.Circuit
import D5.S3.Geometry.PlanarTriangulation.Weights.OptimalMesh

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

/-- Move along a four-point affine relation until one of its positive
    coefficients loses all of its weight. -/
theorem represents_omit_positive (p : Fin 4 → Point) (d w : Fin 4 → ℝ)
    {x : Point} (hw : represents p x w)
    (h0 : 0 < d 0) (h1 : 0 < d 1) (h2 : d 2 ≤ 0) (h3 : d 3 ≤ 0)
    (hd : ∑ i, d i = 0) (hp : ∑ i, d i • p i = 0) :
    ∃ u, represents p x u ∧ (u 0 = 0 ∨ u 1 = 0) := by
  let c := min (w 0 / d 0) (w 1 / d 1)
  let u (i : Fin 4) := w i - c * d i
  have hc : 0 ≤ c := le_min (div_nonneg (hw.1 0) h0.le) (div_nonneg (hw.1 1) h1.le)
  have c0 : c * d 0 ≤ w 0 := (le_div_iff₀ h0).mp (min_le_left ..)
  have c1 : c * d 1 ≤ w 1 := (le_div_iff₀ h1).mp (min_le_right ..)
  refine ⟨u, ⟨?_,?_,?_⟩,?_⟩
  · intro i
    apply sub_nonneg.mpr
    fin_cases i
    · exact c0
    · exact c1
    · exact (mul_nonpos_of_nonneg_of_nonpos hc h2).trans (hw.1 2)
    · exact (mul_nonpos_of_nonneg_of_nonpos hc h3).trans (hw.1 3)
  · simp only [u,sum_sub_distrib,← mul_sum,hd,mul_zero,sub_zero,hw.2.1]
  · simp only [u,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hp,smul_zero,sub_zero,hw.2.2]
  · rcases le_total (w 0 / d 0) (w 1 / d 1) with h | h
    · left
      change w 0 - min (w 0 / d 0) (w 1 / d 1) * d 0 = 0
      rw [min_eq_left h,div_mul_cancel₀ _ h0.ne',sub_self]
    · right
      change w 1 - min (w 0 / d 0) (w 1 / d 1) * d 1 = 0
      rw [min_eq_right h,div_mul_cancel₀ _ h1.ne',sub_self]

theorem hull_covered_by_diagonal_triangles (p : Fin 4 → Point)
    (hp : Function.Injective p)
    (hc : (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty) :
    convexHull ℝ (Set.range p) =
      convexHull ℝ (Set.range p \ {p 0}) ∪ convexHull ℝ (Set.range p \ {p 1}) := by
  classical
  apply Set.Subset.antisymm ?_ (Set.union_subset (convexHull_mono Set.sdiff_subset) (convexHull_mono Set.sdiff_subset))
  intro x hx
  obtain ⟨w,hw,_⟩ := exists_min_height p hp (fun _ => 0) hx
  obtain ⟨d,h0,h1,h2,h3,hd,hv⟩ := crossing_diagonals_circuit p hc
  obtain ⟨u,hu,hh⟩ := represents_omit_positive p d w hw h0 h1 h2.le h3.le hd hv
  have omit_vertex (i : Fin 4) (hi : u i = 0) : x ∈ convexHull ℝ (Set.range p \ {p i}) := by
    let S := (Finset.univ : Finset (Fin 4)).erase i
    have hS : supportedOn S u := fun j hj => by
      have he : j = i := by simpa [S] using hj
      exact he.symm ▸ hi
    apply convexHull_mono _ (supported_hull_from_weights p S hu hS)
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨mem_range_self j, fun he => (mem_erase.mp hj).1 (hp he)⟩
  exact hh.elim (fun h => Or.inl (omit_vertex 0 h)) (fun h => Or.inr (omit_vertex 1 h))

end D5.S3.Geometry.PlanarTriangulation
