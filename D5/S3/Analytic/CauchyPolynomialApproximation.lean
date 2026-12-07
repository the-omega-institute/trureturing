/- GID: D5/S3/Analytic/CauchyPolynomialApproximation
   generality: G
   mirror-B: D5/B/S3/Analytic/CauchyPolynomialApproximation
   mirror-E: none(waiver:analytic-approximation)
   anchors: [mathlib/module/Mathlib.Analysis.Complex.CauchyIntegral]
   utility: none
   digest: Cauchy coefficients give geometric Taylor remainders and real polynomial approximants. -/

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cauchy bounds for polynomial approximation

The Cauchy integral bounds the Taylor coefficients by the boundary norm.
Summing the shifted geometric majorant gives a quantitative error on a smaller
closed disk. Real and imaginary coefficient polynomials fit the Fejér rule on
the interval from one to two.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Analytic.CauchyPolynomialApproximation

open Complex Finset Metric Polynomial Set
open scoped BigOperators NNReal

/-- On the closed disk of radius `q * r`, the Taylor terms after degree `d`
have total norm at most `M * q^(d+1) / (1-q)`, given a boundary bound `M`
on the circle of radius `r`. -/
theorem cauchy_taylor_remainder_le {f : ℂ → ℂ} {c : ℂ} {r : ℝ≥0}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall c r))
    {M : ℝ} (hM : ∀ w ∈ sphere c r, ‖f w‖ ≤ M)
    (d : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {z : ℂ} (hz : ‖z - c‖ ≤ q * (r : ℝ)) :
    ‖f z - ∑ n ∈ range (d + 1), cauchyPowerSeries f c r n (fun _ => z - c)‖ ≤
      M * q ^ (d + 1) / (1 - q) := by
  have hr' : 0 < (r : ℝ) := hr
  have hcircle : (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c r θ)‖) ≤ M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * Real.pi) (C := M)
      (f := fun θ => ‖f (circleMap c r θ)‖) (fun θ _ => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hM _ (circleMap_mem_sphere _ r.coe_nonneg _))
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
    calc
      _ ≤ (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c r θ)‖‖ :=
        mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = M := by field_simp
  let term (n : ℕ) := cauchyPowerSeries f c r n (fun _ => z - c)
  have hterm (n : ℕ) : ‖term n‖ ≤ M * q ^ n := by
    have hcoef : ‖cauchyPowerSeries f c r n‖ ≤ M * (r : ℝ)⁻¹ ^ n := by
      have h := norm_cauchyPowerSeries_le f c r n
      rw [abs_of_nonneg r.coe_nonneg] at h
      exact h.trans (mul_le_mul_of_nonneg_right hcircle (by positivity))
    have hMq : 0 ≤ M := (norm_nonneg _).trans (hM _ (circleMap_mem_sphere _ r.coe_nonneg 0))
    have hratio : (r : ℝ)⁻¹ * ‖z - c‖ ≤ q := by
      calc
        _ ≤ (r : ℝ)⁻¹ * (q * (r : ℝ)) := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = q := by field_simp
    calc
      ‖term n‖ ≤ (M * (r : ℝ)⁻¹ ^ n) * ‖z - c‖ ^ n := by
        simpa only [term, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (ContinuousMultilinearMap.le_of_opNorm_le hcoef (fun _ => z - c))
      _ = M * ((r : ℝ)⁻¹ * ‖z - c‖) ^ n := by rw [mul_pow, mul_assoc]
      _ ≤ M * q ^ n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hratio _) hMq
  have hz' : z ∈ Metric.eball c r := by
    rw [Metric.eball_coe, mem_ball_iff_norm]
    exact hz.trans_lt (mul_lt_of_lt_one_left hr' hq1)
  have hsum : HasSum term (f z) := (hf.hasFPowerSeriesOnBall hr).hasSum_sub hz'
  let k := d + 1
  have hgeom : Summable (fun n : ℕ => (M * q ^ k) * q ^ n) :=
    (summable_geometric_of_lt_one hq hq1).mul_left _
  have htail (n : ℕ) : ‖term (n + k)‖ ≤ (M * q ^ k) * q ^ n := by
    simpa only [add_comm n k, pow_add, ← mul_assoc] using hterm (n + k)
  have habs : Summable (fun n : ℕ => ‖term (n + k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail hgeom
  have hsplit : f z - (∑ n ∈ range k, term n) = ∑' n : ℕ, term (n + k) := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add k, add_sub_cancel_left]
  change ‖f z - ∑ n ∈ range k, term n‖ ≤ M * q ^ k / (1 - q)
  rw [hsplit]
  calc
    _ ≤ ∑' n : ℕ, ‖term (n + k)‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' n : ℕ, (M * q ^ k) * q ^ n := habs.tsum_le_tsum htail hgeom
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1, div_eq_mul_inv]

private theorem half_le_re_of_mem_block_disk {z : ℂ}
    (hz : z ∈ closedBall (((3 / 2 : ℝ) : ℂ)) 1) : (1 / 2 : ℝ) ≤ z.re := by
  have hz' : ‖z - ((3 / 2 : ℝ) : ℂ)‖ ≤ 1 := mem_closedBall_iff_norm.mp hz
  have hre := Complex.abs_re_le_norm (z - ((3 / 2 : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [neg_abs_le (z.re - 3 / 2)]

private theorem norm_cpow_block_le {z s : ℂ} {A : ℝ}
    (hz : z ∈ closedBall (((3 / 2 : ℝ) : ℂ)) 1) (hs : ‖s‖ ≤ A) :
    ‖z ^ (-s - 1)‖ ≤ Real.exp ((A + 1) * (Real.log (5 / 2) + Real.pi)) := by
  have hzlow : (1 / 2 : ℝ) ≤ ‖z‖ :=
    (half_le_re_of_mem_block_disk hz).trans (Complex.re_le_norm z)
  have hz' : ‖z - ((3 / 2 : ℝ) : ℂ)‖ ≤ 1 := mem_closedBall_iff_norm.mp hz
  have hzup : ‖z‖ ≤ (5 / 2 : ℝ) := by
    calc
      ‖z‖ ≤ ‖z - ((3 / 2 : ℝ) : ℂ)‖ + ‖((3 / 2 : ℝ) : ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hzlow
  have hlog : |Real.log ‖z‖| ≤ Real.log (5 / 2) := by
    refine abs_le.mpr ⟨?_, Real.log_le_log hn hzup⟩
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity) (by linarith [hzlow])
  have hlognorm : ‖Complex.log z‖ ≤ Real.log (5 / 2) + Real.pi := by
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (by simpa only [Complex.log_re, Complex.log_im] using add_le_add hlog (abs_arg_le_pi z))
  have hexp : ‖-s - 1‖ ≤ A + 1 := by
    refine (norm_sub_le (-s) (1 : ℂ)).trans ?_
    simpa only [norm_neg, norm_one] using (add_le_add_left hs (1 : ℝ))
  rw [Complex.cpow_def_of_ne_zero (norm_pos_iff.mp hn)]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, mul_comm (A + 1)]
  exact mul_le_mul hlognorm hexp (norm_nonneg _) ((norm_nonneg _).trans hlognorm)

/-- The Mellin power factor on the unit block preserves geometric polynomial
approximation. The constant depends on the exponent only through its norm
bound, so the same constant serves every exponent in a fixed compact set. -/
theorem exists_cpow_polynomial_approximation {f : ℂ → ℂ} {B A : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall (((3 / 2 : ℝ) : ℂ)) 1))
    (hB : ∀ z ∈ sphere (((3 / 2 : ℝ) : ℂ)) 1, ‖f z‖ ≤ B)
    (d : ℕ) {s : ℂ} (hs : ‖s‖ ≤ A) :
    ∃ p q : ℝ[X], p.degree < (d + 1 : ℕ) ∧ q.degree < (d + 1 : ℕ) ∧
      ∀ t ∈ Icc (1 : ℝ) 2,
        ‖f (t : ℂ) * (t : ℂ) ^ (-s - 1) -
            (((p.eval t : ℝ) : ℂ) + ((q.eval t : ℝ) : ℂ) * I)‖ ≤
          B * Real.exp ((A + 1) * (Real.log (5 / 2) + Real.pi)) * (1 / 2 : ℝ) ^ d := by
  let c : ℂ := ((3 / 2 : ℝ) : ℂ)
  let F : ℂ → ℂ := fun z => f z * z ^ (-s - 1)
  have hF : DifferentiableOn ℂ F (closedBall c 1) :=
    hf.mul (differentiableOn_id.cpow_const (fun z hz =>
      mem_slitPlane_iff.mpr (Or.inl ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
        (half_le_re_of_mem_block_disk hz)))))
  have hbound (z : ℂ) (hz : z ∈ sphere c 1) :
      ‖F z‖ ≤ B * Real.exp ((A + 1) * (Real.log (5 / 2) + Real.pi)) := by
    change ‖f z * z ^ (-s - 1)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hB z hz) (norm_cpow_block_le (sphere_subset_closedBall hz) hs)
      (norm_nonneg _) ((norm_nonneg _).trans (hB z hz))
  let a (n : ℕ) := cauchyPowerSeries F c 1 n (fun _ => 1)
  let part (b : ℕ → ℝ) : ℝ[X] :=
    ∑ n ∈ range (d + 1), C (b n) * (X - C (3 / 2)) ^ n
  have hdegree (b : ℕ → ℝ) : (part b).degree < (d + 1 : ℕ) := by
    have hlinear : (X - C (3 / 2 : ℝ)).natDegree ≤ 1 := by
      have h := natDegree_sub_le (X : ℝ[X]) (C (3 / 2))
      simpa only [natDegree_X, natDegree_C, max_eq_left (Nat.zero_le 1)] using h
    have hnat : (part b).natDegree ≤ d := by
      apply natDegree_sum_le_of_forall_le
      intro n hn
      refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
      have hn' : n ≤ d := Nat.le_of_lt_succ (mem_range.mp hn)
      simpa only [mul_one] using (Nat.mul_le_mul_left n hlinear).trans (by simpa using hn')
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat))
  refine ⟨part (fun n => (a n).re), part (fun n => (a n).im), hdegree _, hdegree _, ?_⟩
  intro t ht
  have ht' : ‖(t : ℂ) - c‖ ≤ (1 / 2 : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    change ‖(t : ℂ) - ((3 / 2 : ℝ) : ℂ)‖ ≤ (1 / 2 : ℝ) * ((1 : ℝ≥0) : ℝ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> norm_num <;> linarith [ht.1, ht.2]
  have hpoly :
      (((part (fun n => (a n).re)).eval t : ℝ) : ℂ) +
        (((part (fun n => (a n).im)).eval t : ℝ) : ℂ) * I =
      ∑ n ∈ range (d + 1), cauchyPowerSeries F c 1 n (fun _ => (t : ℂ) - c) := by
    simp only [part, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hterm :
        cauchyPowerSeries F c 1 n (fun _ => (t : ℂ) - c) = ((t : ℂ) - c) ^ n * a n := by
      have h := (cauchyPowerSeries F c 1 n).map_smul_univ (fun _ => (t : ℂ) - c) (fun _ => 1)
      simpa only [a, smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] using h
    conv_rhs => rw [hterm, ← Complex.re_add_im (a n)]
    unfold c
    ring
  rw [hpoly]
  have hrem := cauchy_taylor_remainder_le (r := 1) (by norm_num) hF hbound d
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ht'
  refine hrem.trans_eq ?_
  rw [pow_succ]
  ring

end D5.S3.Analytic.CauchyPolynomialApproximation
