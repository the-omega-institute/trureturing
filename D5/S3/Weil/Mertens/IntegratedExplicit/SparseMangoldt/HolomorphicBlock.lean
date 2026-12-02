/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/HolomorphicBlock
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/HolomorphicBlock
   mirror-E: none(waiver:analytic-majorant)
   anchors: []
   utility: none
   digest: The centered dyadic Mangoldt series is holomorphic and bounded on the unit block disk. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Holomorphic dyadic Mangoldt blocks

The geometric majorant for the centered exponential series gives local normal
convergence in the right half-plane and a bound on the closed unit block disk.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock

open ArithmeticFunction Complex Metric Set
open D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples

private def term (N : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (vonMangoldt n : ℂ) * Complex.exp (-(n : ℂ) / ((N : ℂ) * z))

/-- The complex centered exponential series at scale `2^j`. -/
def centeredBlock (j : ℕ) (z : ℂ) : ℂ :=
  (∑' n : ℕ, term ((2 : ℝ) ^ j) n z) - ((2 : ℂ) ^ j) * z

private theorem term_majorant {N a : ℝ} (hN : 1 ≤ N) (ha : 0 < a)
    {z : ℂ} (hz : 2 * a ≤ z⁻¹.re) (n : ℕ) :
    ‖term N n z‖ ≤ (Real.log N + a⁻¹) * Real.exp (-a / N) ^ n := by
  have hN0 : 0 < N := by linarith
  let u := (n : ℝ) / N
  have hu : 0 ≤ u := by positivity
  have hΛ : vonMangoldt n ≤ Real.log N + u := by
    by_cases hn : n = 0
    · simp [hn, u, Real.log_nonneg hN]
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn0 hN0)
    rw [Real.log_div hn0.ne' hN0.ne'] at hlog
    exact vonMangoldt_le_log.trans (by dsimp [u]; linarith)
  have hre : (-(n : ℂ) / ((N : ℂ) * z)).re = -u * z⁻¹.re := by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← ofReal_natCast, ← ofReal_neg,
      ← ofReal_inv, ← ofReal_mul]
    simp only [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      u, div_eq_mul_inv, neg_mul]
  have hdecay : Real.exp (-(a * u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hu))
  have huDecay : u * Real.exp (-(a * u)) ≤ a⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
      le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a * u)]
  have hpow : Real.exp (-(a * u)) = Real.exp (-a / N) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [u]
    ring
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg, Complex.norm_exp, hre, ← hpow]
  calc
    _ ≤ vonMangoldt n * Real.exp (-(a * u) + -(a * u)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) vonMangoldt_nonneg
      nlinarith [mul_le_mul_of_nonneg_left hz hu]
    _ = (vonMangoldt n * Real.exp (-(a * u))) * Real.exp (-(a * u)) := by
      rw [Real.exp_add, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        _ ≤ (Real.log N + u) * Real.exp (-(a * u)) :=
          mul_le_mul_of_nonneg_right hΛ (Real.exp_pos _).le
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (mul_le_of_le_one_right (Real.log_nonneg hN) hdecay) huDecay

private theorem geometric_sum_bound {v : ℝ} (hv : 0 < v) :
    (1 - Real.exp (-v))⁻¹ ≤ 1 + v⁻¹ := by
  have hq : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv)
  rw [← one_div, div_le_iff₀ (sub_pos.mpr hq), Real.exp_neg]
  field_simp [hv.ne', (Real.exp_pos v).ne']
  nlinarith [Real.add_one_le_exp v]

private theorem disk_bounds {z : ℂ} (hz : z ∈ closedBall ((3 / 2 : ℝ) : ℂ) 1) :
    (1 / 2 : ℝ) ≤ z.re ∧ ‖z‖ ≤ 5 / 2 := by
  have hd := mem_closedBall_iff_norm.mp hz
  have hre := Complex.abs_re_le_norm (z - ((3 / 2 : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  refine ⟨by linarith [neg_abs_le (z.re - 3 / 2)], ?_⟩
  calc
    ‖z‖ ≤ ‖z - ((3 / 2 : ℝ) : ℂ)‖ + ‖((3 / 2 : ℝ) : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith

/-- The series agrees with the centered real series on positive arguments, is holomorphic on
the right half-plane, and has norm at most `653 * 2^j * (j+1)` on the closed block disk. -/
theorem centeredBlock_spec (j : ℕ) :
    EqOn (fun t : ℝ => centeredBlock j t)
      (fun t => (centered ((2 : ℝ) ^ j * t) : ℂ)) (Ioi 0) ∧
    DifferentiableOn ℂ (centeredBlock j) {z : ℂ | 0 < z.re} ∧
    ∀ z ∈ closedBall ((3 / 2 : ℝ) : ℂ) 1,
      ‖centeredBlock j z‖ ≤ 653 * (2 : ℝ) ^ j * (j + 1) := by
  let N := (2 : ℝ) ^ j
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hN0 : 0 < N := by linarith
  have hNc : (N : ℂ) = (2 : ℂ) ^ j := by simp [N]
  have hgeom {a : ℝ} (ha : 0 < a) :
      HasSum (fun n : ℕ => Real.exp (-a / N) ^ n) (1 - Real.exp (-a / N))⁻¹ :=
    hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hN0))
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    change (∑' n : ℕ, term N n t) - (2 : ℂ) ^ j * t = (centered (N * t) : ℂ)
    rw [← hNc]
    simp only [centered, term, Complex.ofReal_sub, Complex.ofReal_tsum, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast]
  · intro z hz
    have hz0 : 0 < z⁻¹.re := by
      rw [Complex.inv_re]
      exact div_pos hz (Complex.normSq_pos.mpr (by
        intro he
        simp [he] at hz))
    let a := z⁻¹.re / 4
    have ha : 0 < a := by dsimp [a]; positivity
    let U := {0}ᶜ ∩ (fun w : ℂ => w⁻¹.re) ⁻¹' Ioi (2 * a)
    have hU : IsOpen U := by
      exact (Complex.continuous_re.comp_continuousOn continuousOn_inv₀).isOpen_inter_preimage
        isOpen_compl_singleton isOpen_Ioi
    have hzU : z ∈ U := by
      refine ⟨?_, ?_⟩
      · intro h
        simp only [mem_singleton_iff] at h
        simp [h] at hz0
      · change 2 * a < z⁻¹.re
        dsimp [a]
        linarith
    have hs : DifferentiableOn ℂ (fun w => ∑' n : ℕ, term N n w) U := by
      apply Complex.differentiableOn_tsum_of_summable_norm ((hgeom ha).summable.mul_left _)
        (fun n w hw => ?_) hU (fun n w hw => term_majorant hN ha (le_of_lt hw.2) n)
      have hw0 : w ≠ 0 := by simpa using hw.1
      have hd : (N : ℂ) * w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hN0.ne') hw0
      have hden : DifferentiableWithinAt ℂ (fun w : ℂ => (N : ℂ) * w) U w :=
        (differentiableWithinAt_const _).mul differentiableWithinAt_id
      exact (differentiableWithinAt_const _).mul
        ((differentiableWithinAt_const _).div hden hd).cexp
    have hsub : DifferentiableOn ℂ (centeredBlock j) U :=
      hs.sub ((differentiableOn_const _).mul differentiableOn_id)
    exact (hsub.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  · intro z hz
    obtain ⟨hre, hnorm⟩ := disk_bounds hz
    have hz0 : z ≠ 0 := by
      intro h
      norm_num [h] at hre
    have hinv : (2 / 25 : ℝ) ≤ z⁻¹.re := by
      rw [Complex.inv_re, le_div_iff₀ (Complex.normSq_pos.mpr hz0), Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg ‖z‖, mul_nonneg (sub_nonneg.mpr hnorm)
        (add_nonneg (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 5 / 2))]
    have hterm := term_majorant hN (show (0 : ℝ) < 1 / 25 by norm_num)
      (by convert hinv using 1; norm_num)
    have hgeo := hgeom (show (0 : ℝ) < 1 / 25 by norm_num)
    have hs := hgeo.summable.mul_left (Real.log N + (1 / 25 : ℝ)⁻¹)
    have habs := Summable.of_nonneg_of_le (fun n => norm_nonneg (term N n z)) hterm hs
    have hval : (∑' n : ℕ, ‖term N n z‖) ≤ (Real.log N + 25) * (1 + 25 * N) := by
      calc
        _ ≤ ∑' n : ℕ, (Real.log N + (1 / 25 : ℝ)⁻¹) * Real.exp (-(1 / 25) / N) ^ n :=
          habs.tsum_le_tsum hterm hs
        _ = (Real.log N + 25) * (1 - Real.exp (-(1 / 25) / N))⁻¹ := by
          rw [tsum_mul_left, hgeo.tsum_eq]
          norm_num
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by linarith [Real.log_nonneg hN])
          have h := geometric_sum_bound (v := (1 / 25) / N) (by positivity)
          rw [← neg_div, inv_div] at h
          convert h using 2
          ring
    have hlog : Real.log N ≤ (j : ℝ) := by
      rw [show N = (2 : ℝ) ^ j by rfl, Real.log_pow]
      have h2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j)
    have hlinear : Real.log N + 25 ≤ 25 * ((j : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hscale : 1 + 25 * N ≤ 26 * N := by linarith
    change ‖(∑' n : ℕ, term N n z) - (2 : ℂ) ^ j * z‖ ≤ 653 * N * (j + 1)
    rw [← hNc]
    calc
      _ ≤ ‖∑' n : ℕ, term N n z‖ + ‖(N : ℂ) * z‖ := norm_sub_le _ _
      _ ≤ (Real.log N + 25) * (1 + 25 * N) + N * (5 / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
        exact add_le_add ((norm_tsum_le_tsum_norm habs).trans hval)
          (mul_le_mul_of_nonneg_left hnorm hN0.le)
      _ ≤ (25 * ((j : ℝ) + 1)) * (26 * N) + N * (5 / 2) :=
        add_le_add_left (mul_le_mul hlinear hscale (by positivity) (by positivity)) _
      _ ≤ _ := by nlinarith [mul_nonneg hN0.le (Nat.cast_nonneg (α := ℝ) j)]

end D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.HolomorphicBlock
