/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/HeightPerturb
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal height perturb lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.MinHeight

namespace D5.S3.Geometry.PlanarTriangulation

open Set
open scoped BigOperators

/-- Compact optimization rules out height-changing perturbations supported
    on vertices which already carry strictly positive weight. -/
theorem height_null_of_internal_direction {ι : Type*} [Fintype ι] (p : ι → Point)
    (h : ι → ℝ) {x : Point} {w : ι → ℝ}
    (hw : represents p x w)
    (hmin : ∀ u, represents p x u → (∑ i, w i * h i) ≤ (∑ i, u i * h i))
    (d : ι → ℝ) (hsupp : ∀ i, w i = 0 → d i = 0)
    (hsum : ∑ i, d i = 0) (hvec : ∑ i, d i • p i = 0) :
    ∑ i, d i * h i = 0 := by
  classical
  let b (i : ι) : ℝ := if 0 < w i then w i / (|d i|+1) else 1
  have hb (i : ι) : 0 < b i := by
    simp only [b]
    split
    · positivity
    · norm_num
  let e : ℝ := (insert 1 (Finset.univ.image b)).min' (by simp)
  have he : 0 < e := by
    have hm := (insert 1 (Finset.univ.image b)).min'_mem (by simp)
    rcases Finset.mem_insert.mp hm with hn | hn
    · change e = 1 at hn
      rw [hn]
      exact zero_lt_one
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hn
      change b i = e at hi
      rw [← hi]
      exact hb i
  have hle (i : ι) : e ≤ b i :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hbound (i : ι) : e * |d i| ≤ w i := by
    by_cases hi : 0 < w i
    · have h := hle i
      have hden : 0 < |d i| + 1 := by positivity
      rw [show b i = w i / (|d i| + 1) by simp [b,hi], le_div_iff₀ hden] at h
      nlinarith only [h, he]
    · have hwi : w i = 0 := le_antisymm (le_of_not_gt hi) (hw.1 i)
      simp [hsupp i hwi,hwi]
  have plus : represents p x (fun i => w i + e * d i) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      have h := mul_le_mul_of_nonneg_left (neg_abs_le (d i)) he.le
      nlinarith only [h,hbound i]
    · simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_zero,add_zero,hw.2.1]
    · simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,hvec,smul_zero,add_zero,hw.2.2]
  have minus : represents p x (fun i => w i + (-e) * d i) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      have h := mul_le_mul_of_nonneg_left (le_abs_self (d i)) he.le
      nlinarith only [h,hbound i]
    · simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_zero,add_zero,hw.2.1]
    · simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,hvec,smul_zero,add_zero,hw.2.2]
  have h1 := hmin _ plus
  have h2 := hmin _ minus
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at h1 h2
  have hpos : 0 ≤ e * (∑ i, d i * h i) := by linarith only [h1]
  have hneg : e * (∑ i, d i * h i) ≤ 0 := by linarith only [h2]
  exact (mul_eq_zero.mp (le_antisymm hneg hpos)).resolve_left he.ne'

end D5.S3.Geometry.PlanarTriangulation
