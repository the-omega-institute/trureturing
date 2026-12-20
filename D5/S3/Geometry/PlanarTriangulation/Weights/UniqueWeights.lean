/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/UniqueWeights
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal unique weights lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.MinimumSupport

namespace D5.S3.Geometry.PlanarTriangulation

open Finset

theorem unique_min_height {ι : Type*} [Fintype ι] (p : ι → Point)
    (h : ι → ℝ) (hg : GeneralHeights p h)
    (hind : ∀ S : Finset ι, S.card ≤ 3 → AffineIndependent ℝ (fun i : S => p i))
    {x : Point} {u v : ι → ℝ}
    (hu : represents p x u) (hv : represents p x v)
    (hum : ∀ w, represents p x w → (∑ i, u i * h i) ≤ (∑ i, w i * h i))
    (hvm : ∀ w, represents p x w → (∑ i, v i * h i) ≤ (∑ i, w i * h i)) :
    u = v := by
  classical
  let w (i : ι) := (2 : ℝ)⁻¹ * (u i + v i)
  have hw : represents p x w := by
    refine ⟨fun i => mul_nonneg (by norm_num) (add_nonneg (hu.1 i) (hv.1 i)), ?_, ?_⟩
    · simp only [w, ← mul_sum, sum_add_distrib, hu.2.1,hv.2.1]
      norm_num
    · simp only [w,mul_smul,add_smul,← smul_sum,sum_add_distrib,hu.2.2,hv.2.2]
      module
  have hsv : (∑ i, u i * h i) = ∑ i, v i * h i := le_antisymm (hum _ hv) (hvm _ hu)
  have hh : (∑ i, w i * h i) = ∑ i, u i * h i := by
    simp only [w,mul_assoc,add_mul,← mul_sum,sum_add_distrib,← hsv]
    ring
  have hwm (a : ι → ℝ) (ha : represents p x a) :
      (∑ i, w i * h i) ≤ ∑ i, a i * h i := hh ▸ hum a ha
  let S := univ.filter (fun i => 0 < w i)
  have hc : S.card ≤ 3 := support_card_at_most_three p h hg hw hwm
  have out (i : ι) (hi : i ∉ S) : u i = 0 ∧ v i = 0 := by
    have hnon : ¬ 0 < w i := fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩)
    have hs : u i + v i ≤ 0 := nonpos_of_mul_nonpos_right (le_of_not_gt hnon) (by norm_num)
    have hu' := hu.1 i
    have hv' := hv.1 i
    constructor <;> linarith only [hs,hu',hv']
  let a (i : S) := u i
  let b (i : S) := v i
  have sum_on_support (f : ι → ℝ) (hf : ∀ i ∉ S, f i = 0) :
      (∑ i : S, f i) = ∑ i, f i := by
    simp only [univ_eq_attach,sum_attach]
    exact sum_subset (subset_univ S) (fun i _ hi => hf i hi)
  have hsum : (∑ i : S, a i) = ∑ i : S, b i := by
    rw [sum_on_support u (fun i hi => (out i hi).1),
      sum_on_support v (fun i hi => (out i hi).2),hu.2.1,hv.2.1]
  have vec_on_support (f : ι → ℝ) (hf : ∀ i ∉ S, f i = 0) :
      (∑ i : S, f i • p i) = ∑ i, f i • p i := by
    let g (i : ι) : Point := f i • p i
    change (∑ i : S, g i) = ∑ i, g i
    rw [univ_eq_attach,sum_attach]
    refine sum_subset (subset_univ S) (fun i _ hi => ?_)
    simp [g,hf i hi]
  have hp : (∑ i : S, a i • p i) = ∑ i : S, b i • p i := by
    rw [vec_on_support u (fun i hi => (out i hi).1),
      vec_on_support v (fun i hi => (out i hi).2),hu.2.2,hv.2.2]
  funext i
  by_cases hi : i ∈ S
  · exact (hind S hc).eq_of_sum_eq_sum hsum hp ⟨i,hi⟩ (mem_univ _)
  · exact (out i hi).1.trans (out i hi).2.symm

end D5.S3.Geometry.PlanarTriangulation
