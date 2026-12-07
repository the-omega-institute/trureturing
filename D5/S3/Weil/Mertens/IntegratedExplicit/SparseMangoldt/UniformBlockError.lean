/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/UniformBlockError
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/UniformBlockError
   mirror-E: none(waiver:analytic-uniform-estimate)
   anchors: []
   utility: none
   digest: The actual sparse Mangoldt observations give a norm-ball uniform block error. -/

import D5.S3.Analytic.CauchyPolynomialApproximation
import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock
import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Uniform block error for sparse Mangoldt samples

The positive quadrature estimate combines the polynomial approximation with
the rounding and truncation bounds for the actual observations.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.UniformBlockError

open D5.S3.Analytic.CauchyPolynomialApproximation
open D5.S3.Analytic.FejerFirstQuadrature
open D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
open D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock
open D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding
open Metric Set MeasureTheory
open scoped BigOperators Interval

private theorem blockDisk_re {z : ℂ} (hz : z ∈ closedBall ((3 / 2 : ℝ) : ℂ) 1) :
    0 < z.re := by
  have hd := mem_closedBall_iff_norm.mp hz
  have hre := Complex.abs_re_le_norm (z - ((3 / 2 : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [neg_abs_le (z.re - 3 / 2)]

private theorem node_mem {m : ℕ} (i : Fin m) : node i ∈ Icc (1 : ℝ) 2 := by
  unfold node
  constructor
  · linarith [Real.neg_one_le_cos (Real.pi * ((i : ℝ) + 1 / 2) / (m : ℝ))]
  · linarith [Real.cos_le_one (Real.pi * ((i : ℝ) + 1 / 2) / (m : ℝ))]

private theorem centeredBlock_differentiableAt (j : ℕ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℂ (centeredBlock j) (t : ℂ) := by
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (centeredBlock_spec j).2.1.differentiableAt (hOpen.mem_nhds (by simpa using ht))

private theorem centeredBlock_deriv_bound (j : ℕ) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    ‖deriv (centeredBlock j) (t : ℂ)‖ ≤ 1306 * (2 : ℝ) ^ j * (j + 1) := by
  have hsub : closedBall (t : ℂ) (1 / 2) ⊆ closedBall ((3 / 2 : ℝ) : ℂ) 1 := by
    have hcenter : dist (t : ℂ) ((3 / 2 : ℝ) : ℂ) ≤ 1 / 2 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z (t : ℂ) ((3 / 2 : ℝ) : ℂ)).trans
      (by linarith [mem_closedBall.mp hz, hcenter]))
  have hdiff : DifferentiableOn ℂ (centeredBlock j) (closedBall (t : ℂ) (1 / 2)) :=
    (centeredBlock_spec j).2.1.mono (fun _ hz => blockDisk_re (hsub hz))
  have hcl : DiffContOnCl ℂ (centeredBlock j) (ball (t : ℂ) (1 / 2)) :=
    hdiff.diffContOnCl_ball Subset.rfl
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 2) hcl
    (fun _ hz => (centeredBlock_spec j).2.2 _ (hsub (sphere_subset_closedBall hz)))
  exact h.trans_eq (by ring)

private theorem centered_rounding_error (j : ℕ) (i : Fin (j + 1)) :
    ‖((centered (rounded j i) : ℝ) : ℂ) -
        ((centered (((2 ^ j : ℕ) : ℝ) * node i) : ℝ) : ℂ)‖ ≤ 653 * ((j : ℝ) + 1) := by
  let N : ℝ := (2 : ℝ) ^ j
  let u : ℝ := (rounded j i : ℝ) / N
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨hlo, hhi, hround⟩ := rounded_interval_error j i
  have hlo' : N ≤ (rounded j i : ℝ) := by dsimp [N]; exact_mod_cast hlo
  have hhi' : (rounded j i : ℝ) ≤ 2 * N := by dsimp [N]; exact_mod_cast hhi
  have hu : u ∈ Icc (1 : ℝ) 2 :=
    ⟨(le_div_iff₀ hN).mpr (by simpa using hlo'), (div_le_iff₀ hN).mpr hhi'⟩
  have hn : node i ∈ Icc (1 : ℝ) 2 := node_mem i
  have huN : N * u = (rounded j i : ℝ) := by dsimp [u]; field_simp
  have hlabel : label j i = N * node i := by simp [label, N]
  have hdiff : u - node i = ((rounded j i : ℝ) - label j i) / N := by
    rw [hlabel, sub_div, mul_comm N, mul_div_cancel_right₀ _ hN.ne']
  have hdist : ‖u - node i‖ ≤ (1 / 2) / N := by
    rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right hround hN.le
  have hderiv (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
      HasDerivAt (fun x : ℝ => centeredBlock j (x : ℂ)) (deriv (centeredBlock j) (t : ℂ)) t :=
    (centeredBlock_differentiableAt j ((by norm_num : (0 : ℝ) < 1).trans_le ht.1)).hasDerivAt.comp_ofReal
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hderiv t ht).differentiableAt)
    (fun t ht => by rw [(hderiv t ht).deriv]; exact centeredBlock_deriv_bound j ht)
    (convex_Icc (1 : ℝ) 2) hn hu
  have hagree (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
      centeredBlock j (t : ℂ) = (centered (N * t) : ℂ) :=
    (centeredBlock_spec j).1 (show t ∈ Ioi 0 from (by norm_num : (0 : ℝ) < 1).trans_le ht.1)
  change ‖centeredBlock j (u : ℂ) - centeredBlock j (node i : ℂ)‖ ≤ _ at h
  rw [hagree u hu, hagree (node i) hn, huN] at h
  have hcast : ((2 ^ j : ℕ) : ℝ) = N := by simp [N]
  rw [hcast]
  calc
    _ ≤ 1306 * N * ((j : ℝ) + 1) * ‖u - node i‖ := h
    _ ≤ 1306 * N * ((j : ℝ) + 1) * ((1 / 2) / N) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = _ := by
      field_simp
      norm_num

private theorem positive_base_norm_cpow {A t : ℝ} {s : ℂ} (hs : ‖s‖ ≤ A)
    (ht : t ∈ Icc (1 : ℝ) 2) : ‖(t : ℂ) ^ (-s - 1)‖ ≤ (2 : ℝ) ^ (A + 1) := by
  have hA : 0 ≤ A := (norm_nonneg s).trans hs
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ((by norm_num : (0 : ℝ) < 1).trans_le ht.1)]
  calc
    _ ≤ t ^ (A + 1) := by
      apply Real.rpow_le_rpow_of_exponent_le ht.1
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith [Complex.abs_re_le_norm s, neg_abs_le s.re]
    _ ≤ _ := Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by linarith)

private theorem sample_error {A : ℝ} {s : ℂ} (hs : ‖s‖ ≤ A)
    (j : ℕ) (i : Fin (j + 1)) :
    ‖sampleIntegrand j s i - blockIntegrand j s (node i)‖ ≤
      725 * ((j : ℝ) + 1) * (2 : ℝ) ^ (A + 1) := by
  obtain ⟨hgap, _, htail⟩ := truncation_gap j i
  have htrunc : ‖(sample j i : ℂ) - (centered (rounded j i) : ℂ)‖ ≤
      72 * ((j : ℝ) + 1) := by
    rw [norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hgap]
    exact htail
  have hcenter :
      ‖(sample j i : ℂ) - (centered (((2 ^ j : ℕ) : ℝ) * node i) : ℂ)‖ ≤
        725 * ((j : ℝ) + 1) := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (centered (rounded j i) : ℂ) _).trans
      (by linarith [htrunc, centered_rounding_error j i])
  unfold sampleIntegrand blockIntegrand
  rw [← sub_mul, norm_mul]
  exact mul_le_mul hcenter (positive_base_norm_cpow hs (node_mem i)) (norm_nonneg _) (by positivity)

/-- A radius-dependent constant for the normalized block error. -/
def uniformBlockConstant (A : ℝ) : ℝ :=
  1306 * Real.exp ((A + 1) * (Real.log (5 / 2) + Real.pi)) + 725 * (2 : ℝ) ^ (A + 1)

/-- For every dyadic block with index at least one and every exponent in the
norm ball of radius `A`, the normalized error using the actual finite samples
is bounded by `uniformBlockConstant A * (j + 1)`. -/
theorem sparse_mangoldt_uniform_block_error (A : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (s : ℂ) (hs : ‖s‖ ≤ A) :
    ‖(∑ i : Fin (j + 1), (weight i : ℂ) * sampleIntegrand j s i) -
      ∫ t in (1 : ℝ)..2, blockIntegrand j s t‖ ≤ uniformBlockConstant A * (j + 1) := by
  have hdiff : DifferentiableOn ℂ (centeredBlock j) (closedBall ((3 / 2 : ℝ) : ℂ) 1) :=
    (centeredBlock_spec j).2.1.mono (fun _ hz => blockDisk_re hz)
  obtain ⟨p, q, hp, hq, happ⟩ := exists_cpow_polynomial_approximation hdiff
    (fun z hz => (centeredBlock_spec j).2.2 z (sphere_subset_closedBall hz)) j hs
  have hEq (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
      blockIntegrand j s t = centeredBlock j (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    have hreal : centeredBlock j (t : ℂ) = (centered ((2 : ℝ) ^ j * t) : ℂ) :=
      (centeredBlock_spec j).1 (show t ∈ Ioi 0 from (by norm_num : (0 : ℝ) < 1).trans_le ht.1)
    rw [hreal]
    simp [blockIntegrand]
  have hcont : ContinuousOn (blockIntegrand j s) (Icc 1 2) := by
    apply ContinuousOn.congr _ hEq
    refine ContinuousOn.mul (fun t ht => ?_) (fun t ht => ?_)
    · exact ((centeredBlock_differentiableAt j
        ((by norm_num : (0 : ℝ) < 1).trans_le ht.1)).continuousAt.comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt
    · have ht' : (t : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
        (Or.inl (by simpa using (by norm_num : (0 : ℝ) < 1).trans_le ht.1))
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const ht').continuousWithinAt
  have hint : IntervalIntegrable (blockIntegrand j s) volume 1 2 :=
    (show ContinuousOn (blockIntegrand j s) (uIcc 1 2) by
      rwa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]).intervalIntegrable
  have hquad := sparse_mangoldt_block_error hj s p q hp hq _ _ hint
    (fun t ht => by rw [hEq t ht]; exact happ t ht) (sample_error hs j)
  have hpow : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  refine hquad.trans_eq ?_
  unfold uniformBlockConstant
  calc
    _ = 1306 * ((j : ℝ) + 1) * Real.exp ((A + 1) * (Real.log (5 / 2) + Real.pi)) *
        ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) + 725 * ((j : ℝ) + 1) * (2 : ℝ) ^ (A + 1) := by ring
    _ = _ := by rw [hpow]; ring

end D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.UniformBlockError
