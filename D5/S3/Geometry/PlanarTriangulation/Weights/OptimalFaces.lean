/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/OptimalFaces
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal optimal faces lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.UniqueWeights

namespace D5.S3.Geometry.PlanarTriangulation

open Finset

/-- Convex weights carried by a subset of a fixed finite vertex set. -/
def supportedOn {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) : Prop :=
  ∀ i ∉ S, w i = 0

/-- Once a convex representation positive at each vertex of a face is
    optimal, all convex representations carried by that face are optimal. -/
theorem propagate_optimal_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (h : ι → ℝ) (S : Finset ι)
    {x y : Point} {w v : ι → ℝ}
    (hw : represents p x w) (hpos : ∀ i ∈ S, 0 < w i)
    (hmin : ∀ u, represents p x u → (∑ i, w i * h i) ≤ (∑ i, u i * h i))
    (hv : represents p y v) (hvS : supportedOn S v)
    (u : ι → ℝ) (hu : represents p y u) :
    (∑ i, v i * h i) ≤ ∑ i, u i * h i := by
  classical
  let b (i : ι) : ℝ := if i ∈ S then w i / (v i + 1) else 1
  have hb (i : ι) : 0 < b i := by
    by_cases hi : i ∈ S
    · have hden : 0 < v i + 1 := by linarith only [hv.1 i]
      simpa only [b, ite_eq_left hi] using div_pos (hpos i hi) hden
    · simp [b,hi]
  let e : ℝ := (insert 1 (univ.image b)).min' (by simp)
  have he : 0 < e := by
    have hm := (insert 1 (univ.image b)).min'_mem (by simp)
    rcases mem_insert.mp hm with hn | hn
    · change e = 1 at hn
      rw [hn]
      exact zero_lt_one
    · obtain ⟨i,_,hi⟩ := mem_image.mp hn
      change b i = e at hi
      rw [← hi]
      exact hb i
  have eb (i : ι) : e ≤ b i := min'_le _ _
    (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  have bound (i : ι) : e * v i ≤ w i := by
    by_cases hi : i ∈ S
    · have eh := eb i
      have hden : 0 < v i + 1 := by linarith only [hv.1 i]
      rw [show b i = w i / (v i + 1) by simp [b,hi], le_div_iff₀ hden] at eh
      nlinarith only [eh, he]
    · rw [hvS i hi,mul_zero]
      exact hw.1 i
  have new : represents p x (fun i => w i + e * (u i - v i)) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      have hnon := mul_nonneg he.le (hu.1 i)
      nlinarith only [bound i,hnon]
    · simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,hw.2.1,hu.2.1,hv.2.1,sub_self,mul_zero,add_zero]
    · simp only [add_smul,mul_smul,sub_smul,sum_add_distrib,← smul_sum,sum_sub_distrib,
        hw.2.2,hu.2.2,hv.2.2,sub_self,smul_zero,add_zero]
  have hh := hmin _ new
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,sub_mul,sum_sub_distrib] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith only [hh]) he)

end D5.S3.Geometry.PlanarTriangulation
