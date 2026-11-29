/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Dual
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The eight signed normal rays decompose every functional with its exact dual mass. -/
import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Plane

compile_only_with_mathlib

namespace OctagonReconstruction

open OctagonPlane (mk)

private theorem adjacent_coordinates (x y : ℝ) :
    ∃ (k : Fin 8) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧
      mk x y = a • normal k + b • normal (k + 1) := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hq : q * Real.sqrt 2 = 1 := by unfold q; nlinarith only [sqrt_two_sq]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · by_cases h : y ≤ x
    · refine ⟨0, x-y, Real.sqrt 2*y, by linarith, mul_nonneg hs hy, ?_⟩
      apply OctagonPlane.ext <;> norm_num [normal, Fin.add_def] <;>
        linear_combination -y * hq
    · refine ⟨1, Real.sqrt 2*x, y-x, mul_nonneg hs hx, by linarith, ?_⟩
      apply OctagonPlane.ext <;> norm_num [normal, Fin.add_def] <;>
        linear_combination -x * hq
  · by_cases h : -y ≤ x
    · refine ⟨7, Real.sqrt 2*(-y), x+y, mul_nonneg hs (by linarith), by linarith, ?_⟩
      apply OctagonPlane.ext <;> norm_num [normal, Fin.add_def] <;>
        first | linear_combination y * hq | linear_combination -y * hq
    · refine ⟨6, -y-x, Real.sqrt 2*x, by linarith, mul_nonneg hs hx, ?_⟩
      apply OctagonPlane.ext <;> norm_num [normal, Fin.add_def] <;>
        first | linear_combination x * hq | linear_combination -x * hq
  · by_cases h : -x ≤ y
    · refine ⟨2, y+x, Real.sqrt 2*(-x), by linarith, mul_nonneg hs (by linarith), ?_⟩
      apply OctagonPlane.ext <;> norm_num [normal, Fin.add_def] <;>
        first | linear_combination x * hq | linear_combination -x * hq
    · refine ⟨3, Real.sqrt 2*y, -x-y, mul_nonneg hs hy, by linarith, ?_⟩
      apply OctagonPlane.ext <;> norm_num [normal, Fin.add_def] <;>
        first | linear_combination y * hq | linear_combination -y * hq
  · by_cases h : x ≤ y
    · refine ⟨4, y-x, Real.sqrt 2*(-y), by linarith, mul_nonneg hs (by linarith), ?_⟩
      apply OctagonPlane.ext <;> norm_num [normal, Fin.add_def] <;>
        linear_combination -y * hq
    · refine ⟨5, Real.sqrt 2*(-x), x-y, mul_nonneg hs (by linarith), by linarith, ?_⟩
      apply OctagonPlane.ext <;> norm_num [normal, Fin.add_def] <;>
        linear_combination -x * hq

private theorem adjacent_contact (k : Fin 8) :
    ∃ v : OctagonPlane, ‖v‖ ≤ 1 ∧ signedFacet k v = 1 ∧ signedFacet (k + 1) v = 1 := by
  let v := mk 1 (Real.sqrt 2 - 1)
  have ht₁ : 1 ≤ Real.sqrt 2 := by
    nlinarith only [sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]
  have ht₂ : Real.sqrt 2 ≤ 2 := by
    nlinarith only [sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]
  have hq : q * Real.sqrt 2 = 1 := by unfold q; nlinarith only [sqrt_two_sq]
  have hv : ‖v‖ ≤ 1 := by
    apply norm_le_iff.mpr
    intro j
    fin_cases j <;> norm_num [normal4, normal, dot, v, abs_le] <;>
      constructor <;> nlinarith only [hq, q_nonneg, q_le_one, ht₁, ht₂]
  refine ⟨rotate k v, by rwa [norm_rotate], ?_, ?_⟩
  · have hh := dot_rotate k (normal 0) v
    rw [rotate_normal, add_zero] at hh
    rw [signedFacet_apply, hh]
    norm_num [normal, dot, v]
  · have hh := dot_rotate k (normal 1) v
    rw [rotate_normal] at hh
    rw [signedFacet_apply, hh]
    norm_num [normal, dot, v]
    linarith only [hq]

/-- Every continuous functional has a nonnegative decomposition into the eight
facet rays whose coefficient sum equals its operator norm. -/
theorem exists_signedFacet_decomposition (f : OctagonPlane →L[ℝ] ℝ) :
    ∃ c : Fin 8 → ℝ, (∀ j, 0 ≤ c j) ∧
      (∑ j, c j • signedFacet j) = f ∧ (∑ j, c j) = ‖f‖ := by
  let x := f (mk 1 0)
  let y := f (mk 0 1)
  have hcoord (v : OctagonPlane) : f v = dot (mk x y) v := by
    have hv : v.x • mk 1 0 + v.y • mk 0 1 = v := by
      apply OctagonPlane.ext <;> norm_num
    calc
      f v = f (v.x • mk 1 0 + v.y • mk 0 1) := congrArg f hv.symm
      _ = dot (mk x y) v := by simp [dot, x, y, mul_comm]
  obtain ⟨k, a, b, ha, hb, hrep⟩ := adjacent_coordinates x y
  have hform : f = a • signedFacet k + b • signedFacet (k + 1) := by
    ext v
    rw [hcoord, hrep]
    simp [dot, add_mul, mul_assoc]
    ring
  have hnorm : a + b = ‖f‖ := by
    obtain ⟨v, hv, h₁, h₂⟩ := adjacent_contact k
    have hvf : f v = a + b := by rw [hform]; simp [h₁, h₂]
    apply le_antisymm
    · have hn := (le_abs_self (f v)).trans (f.le_opNorm v)
      rw [hvf] at hn
      simpa using hn.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg f))
    · calc
        ‖f‖ = ‖a • signedFacet k + b • signedFacet (k + 1)‖ := congrArg norm hform
        _ ≤ ‖a • signedFacet k‖ + ‖b • signedFacet (k + 1)‖ := norm_add_le _ _
        _ = a + b := by simp [norm_smul, norm_signedFacet, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
  let c (j : Fin 8) := (if j = k then a else 0) + (if j = k + 1 then b else 0)
  refine ⟨c, fun j => add_nonneg (by split <;> positivity) (by split <;> positivity), ?_, ?_⟩
  · rw [hform]
    simp [c, add_smul, Finset.sum_add_distrib, ite_smul]
  · simpa [c, Finset.sum_add_distrib] using hnorm

end OctagonReconstruction
