/- GID: D5/S3/Analytic/SeriesInequalities/OccilQuadraticCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/SeriesInequalities/OccilQuadraticCorrection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The common quadratic correction has negative Bernstein increment coefficients. -/

import D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact centered quadratic formulas for both Bernstein corrections. -/

open Polynomial Finset Filter
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.SeriesInequalities.OccilQuadraticCorrection

open OccilBernsteinCorrectionRefutation (B admissible maxError midpointError realization)

/-- A quadratic centered at the midpoint of the unit interval. -/
def quadratic (a b x : ℝ) : ℝ := b + a * (x - 1 / 2) ^ 2

/-- The midpoint-corrected sample polynomial. -/
def corrected (a b : ℝ) (n : ℕ) : ℝ[X] :=
  B n (quadratic a b) - C (midpointError (quadratic a b) n)

private theorem weighted_quadratic (n : ℕ) (x u v w : ℝ) :
    (∑ j ∈ range (n + 1),
      (u + v * (j : ℝ) + w * ((j : ℝ) * ((j : ℝ) - 1))) *
        (bernsteinPolynomial ℝ n j).eval x) =
      u + v * ((n : ℝ) * x) + w * ((n : ℝ) * ((n : ℝ) - 1) * x ^ 2) := by
  have cast_mul_pred (k : ℕ) : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    cases k with
    | zero => simp
    | succ k => simp [Nat.cast_succ]
  have h0 := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
  have h1 := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ n)
  have h2 := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_mul_smul ℝ n)
  simp only [eval_finsetSum, eval_one] at h0
  simp only [eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast, eval_X] at h1
  simp only [eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast, cast_mul_pred, eval_pow,
    eval_X, mul_assoc] at h2
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2,
    mul_one]

private theorem sample_error (a b : ℝ) (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (B n (quadratic a b)).eval x - quadratic a b x = a * x * (1 - x) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := weighted_quadratic n x (b + a / 4) (a / (n : ℝ) ^ 2 - a / n)
    (a / (n : ℝ) ^ 2)
  have he : (B n (quadratic a b)).eval x =
      b + a / 4 + (a / (n : ℝ) ^ 2 - a / n) * ((n : ℝ) * x) +
        (a / (n : ℝ) ^ 2) * ((n : ℝ) * ((n : ℝ) - 1) * x ^ 2) := by
    rw [← h]
    simp only [B, eval_finsetSum, eval_mul, eval_C]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    unfold quadratic
    field_simp; ring
  rw [he, quadratic]
  field_simp; ring

private theorem attained_error (a b : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n) :
    maxError (quadratic a b) n (a / (4 * n)) ∧
      midpointError (quadratic a b) n = a / (4 * n) := by
  have midpoint : midpointError (quadratic a b) n = a / (4 * n) := by
    unfold midpointError
    rw [sample_error a b n hn, abs_of_nonneg (by positivity)]
    ring
  refine ⟨⟨?_, ⟨1/2, by norm_num, midpoint⟩⟩, midpoint⟩
  intro x hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sample_error a b n hn,
    abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg ha hx.1) (sub_nonneg.mpr hx.2)) hn'.le)]
  rw [show a / (4 * (n : ℝ)) = (a / 4) / n by ring]
  exact div_le_div_of_nonneg_right
    (calc
      a * x * (1 - x) = a * (x * (1 - x)) := by ring
      _ ≤ a * (1 / 4) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - 1/2)]) ha
      _ = a / 4 := by ring) hn'.le

private theorem corrected_eval (a b : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (corrected a b n).eval x = b + a * (1 - 1 / (n : ℝ)) * (x - 1/2) ^ 2 := by
  simp only [corrected, eval_sub, eval_C, (attained_error a b ha n hn).2]
  rw [sub_eq_iff_eq_add.mp (sample_error a b n hn x)]
  unfold quadratic
  ring

private theorem corrected_bound (a b : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ quadratic a b x - (corrected a b n).eval x ∧
      quadratic a b x - (corrected a b n).eval x ≤ a / (4 * n) := by
  rw [corrected_eval a b ha n hn, quadratic, show
    b + a * (x - 1/2)^2 - (b + a * (1 - 1 / (n : ℝ)) * (x - 1/2)^2) =
      (a / n) * (x - 1/2)^2 by ring]
  have h : (x - 1/2)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hmul : 0 ≤ a / (n : ℝ) := by positivity
  exact ⟨mul_nonneg hmul (sq_nonneg _), by
    convert mul_le_mul_of_nonneg_left h hmul using 1
    ring⟩

private theorem admissible_quadratic (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : b + a / 4 ≤ 1) :
    admissible (quadratic a b) := by
  constructor
  · intro x hx
    have h : (x - 1/2)^2 ≤ 1/4 := by
      nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    refine ⟨by unfold quadratic; positivity, ?_⟩
    have hh := mul_le_mul_of_nonneg_left h ha
    unfold quadratic
    linarith
  · intro x _ y _ t ht
    have h : 0 ≤ a * (t * (1 - t)) * (x - y)^2 :=
      mul_nonneg (mul_nonneg ha (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))) (sq_nonneg _)
    have he : t * quadratic a b x + (1 - t) * quadratic a b y -
        quadratic a b (t * x + (1 - t) * y) = a * (t * (1 - t)) * (x - y)^2 := by
      unfold quadratic
      ring
    linarith

private theorem increment_formula (a b : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n) :
    corrected a b (2 * n) - corrected a b n =
      C (a / (2 * (n : ℝ))) * (X - C (1/2)) ^ 2 := by
  apply Polynomial.funext
  intro x
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X,
    corrected_eval a b ha n hn, corrected_eval a b ha (2 * n) (by omega), Nat.cast_mul,
    Nat.cast_ofNat]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp; ring

private theorem square_representation (c : ℝ) (d : ℕ) (hd : 2 ≤ d) :
    ∃ coeff : Fin (d + 1) → ℝ, C c * (X - C (1 / 2)) ^ 2 = realization d coeff := by
  let coeff (j : ℕ) : ℝ :=
    c / 4 + (-c / (d : ℝ)) * (j : ℝ) +
      (c / ((d : ℝ) * ((d : ℝ) - 1))) * ((j : ℝ) * ((j : ℝ) - 1))
  refine ⟨fun j => coeff j.val, ?_⟩
  apply Polynomial.funext
  intro x
  simp only [realization, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  rw [Fin.sum_univ_eq_sum_range (fun j => coeff j * (bernsteinPolynomial ℝ d j).eval x)]
  unfold coeff
  rw [weighted_quadratic]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring

private theorem negative_square_coefficient (c : ℝ) (hc : 0 < c) (d : ℕ)
    (coeff : Fin (d + 1) → ℝ) (he : C c * (X - C (1/2)) ^ 2 = realization d coeff) :
    ∃ j, coeff j < 0 := by
  by_contra! hnonneg
  have hpos (j : Fin (d + 1)) : 0 < (bernsteinPolynomial ℝ d j).eval (1/2) := by
    have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
    have hchoose : (0 : ℝ) < (d.choose j.val : ℝ) := by
      exact_mod_cast Nat.choose_pos hj
    simpa only [bernsteinPolynomial, eval_mul, eval_pow, eval_X, eval_sub, eval_one,
      eval_natCast] using
      mul_pos (mul_pos hchoose (pow_pos (by norm_num : (0 : ℝ) < 1/2) j.val))
        (pow_pos (by norm_num : (0 : ℝ) < 1 - 1/2) (d - j.val))
  have hzero := congrArg (Polynomial.eval (1/2 : ℝ)) he
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, realization, eval_finsetSum] at hzero
  have hz (j : Fin (d + 1)) : coeff j = 0 :=
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hnonneg i) (hpos i).le)).mp hzero.symm j (mem_univ j))).resolve_right
        (hpos j).ne'
  have he0 := congrArg (Polynomial.eval (0 : ℝ)) he
  simp [realization, hz] at he0
  nlinarith

/-- Both corrections agree at every positive scale. Their common sequence converges uniformly
from below, and every normalized Bernstein representation of the increment has a negative entry. -/
theorem quadratic_corrections (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : b + a / 4 ≤ 1) :
    admissible (quadratic a b) ∧
    (∀ x : ℝ, quadratic a b (1 - x) = quadratic a b x) ∧
    (∀ n : ℕ, 0 < n →
      maxError (quadratic a b) n (a / (4 * n)) ∧
      midpointError (quadratic a b) n = a / (4 * n) ∧
      (∀ M : ℝ, maxError (quadratic a b) n M → B n (quadratic a b) - C M = corrected a b n) ∧
      (∀ x : ℝ, (corrected a b n).eval x =
        b + a * (1 - 1 / (n : ℝ)) * (x - 1/2)^2) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ quadratic a b x - (corrected a b n).eval x ∧
        quadratic a b x - (corrected a b n).eval x ≤ a / (4 * n)) ∧
      (corrected a b (2 * n) - corrected a b n =
        C (a / (2 * (n : ℝ))) * (X - C (1/2))^2) ∧
      ∀ d : ℕ, 2 ≤ d →
        (∃ coeff, corrected a b (2 * n) - corrected a b n = realization d coeff) ∧
        ∀ coeff, corrected a b (2 * n) - corrected a b n = realization d coeff →
          ∃ j, coeff j < 0) ∧
    TendstoUniformlyOn (fun n x => (corrected a b n).eval x)
      (quadratic a b) atTop (Set.Icc 0 1) := by
  refine ⟨admissible_quadratic a b ha.le hb hab, ?_, ?_, ?_⟩
  · intro x
    unfold quadratic
    ring
  · intro n hn
    obtain ⟨hm, hmid⟩ := attained_error a b ha.le n hn
    have hinc := increment_formula a b ha.le n hn
    refine ⟨hm, hmid, ?_, corrected_eval a b ha.le n hn, corrected_bound a b ha.le n hn, hinc, ?_⟩
    · intro M hM
      obtain ⟨x, hx, hxM⟩ := hM.2
      obtain ⟨y, hy, hym⟩ := hm.2
      have hle := hm.1 x hx
      have hge := hM.1 y hy
      rw [hxM] at hle
      rw [hym] at hge
      rw [corrected, hmid, le_antisymm hle hge]
    · intro d hd
      rw [hinc]
      exact ⟨square_representation _ d hd, negative_square_coefficient _ (by positivity) d⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (a / 4) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (gt_mem_nhds hε)] with n hn hbound
    intro x hx
    have h := corrected_bound a b ha.le n hn x hx
    rw [Real.dist_eq, abs_of_nonneg h.1]
    exact h.2.trans_lt (by simpa only [div_div, mul_comm] using hbound)

#print axioms quadratic_corrections

end D5.S3.Analytic.SeriesInequalities.OccilQuadraticCorrection
