/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding
   mirror-E: none(waiver:universal-truncation-estimate)
   anchors: []
   utility: none
   digest: Nearest integer rounding and exponential tail bounds for the finite Mangoldt samples. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rounding and truncation of sparse Mangoldt samples

The integer denominator stays in the same dyadic block as the real label.
Splitting the exponential beyond the cutoff gives a summable geometric majorant.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding

open D5.S3.Analytic.FejerFirstQuadrature
open D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
open scoped BigOperators

/-- Nearest integer rounding preserves the dyadic interval and moves the
sample argument by at most one half. -/
theorem rounded_interval_error (j : ℕ) (i : Fin (j + 1)) :
    2 ^ j ≤ rounded j i ∧ rounded j i ≤ 2 * 2 ^ j ∧
      |(rounded j i : ℝ) - label j i| ≤ 1 / 2 := by
  have hcos := Real.neg_one_le_cos (Real.pi * ((i : ℝ) + 1 / 2) / ((j + 1 : ℕ) : ℝ))
  have hcos' := Real.cos_le_one (Real.pi * ((i : ℝ) + 1 / 2) / ((j + 1 : ℕ) : ℝ))
  have hnode : 1 ≤ node i ∧ node i ≤ 2 := by
    unfold node
    constructor <;> linarith
  have hN : 0 ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlow : ((2 ^ j : ℕ) : ℝ) ≤ label j i := by
    simpa [label] using mul_le_mul_of_nonneg_left hnode.1 hN
  have hhigh : label j i ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
    simpa [label, mul_comm] using mul_le_mul_of_nonneg_left hnode.2 hN
  have harg : 0 ≤ label j i + 1 / 2 := by linarith
  refine ⟨Nat.le_floor (by linarith), ?_, ?_⟩
  · unfold rounded
    apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt harg).2
    have hhigh' : label j i ≤ 2 * (2 : ℝ) ^ j := by simpa using hhigh
    push_cast
    linarith
  · have hfloor := Nat.floor_le harg
    have hsucc := Nat.lt_floor_add_one (label j i + 1 / 2)
    unfold rounded
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem geometric_majorant {N : ℝ} (hN : 1 ≤ N) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / (4 * N)) ≤
      (Real.log N + 8) * Real.exp (-1 / (8 * N)) ^ n := by
  have hN0 : 0 < N := by linarith
  rcases n with _ | n
  · simp only [ArithmeticFunction.map_zero, zero_mul, pow_zero, mul_one]
    linarith [Real.log_nonneg hN]
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  let u := ((n + 1 : ℕ) : ℝ) / N
  have hu : 0 < u := div_pos hn hN0
  have hΛ : ArithmeticFunction.vonMangoldt (n + 1) ≤ Real.log N + u := by
    have hlog := Real.log_le_sub_one_of_pos hu
    dsimp [u] at hlog ⊢
    rw [Real.log_div hn.ne' hN0.ne'] at hlog
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n + 1)]
  have hsmall : u * Real.exp (-u / 8) ≤ 8 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (u / 8)]
  have hdecay : Real.exp (-u / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hexp : Real.exp (-1 / (8 * N)) ^ (n + 1) = Real.exp (-u / 8) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [u]
    ring
  rw [hexp]
  calc
    _ = (ArithmeticFunction.vonMangoldt (n + 1) * Real.exp (-u / 8)) *
          Real.exp (-u / 8) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [u]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        _ ≤ (Real.log N + u) * Real.exp (-u / 8) :=
          mul_le_mul_of_nonneg_right hΛ (Real.exp_pos _).le
        _ = Real.log N * Real.exp (-u / 8) + u * Real.exp (-u / 8) := add_mul ..
        _ ≤ _ := add_le_add (mul_le_of_le_one_right (Real.log_nonneg hN) hdecay) hsmall

private theorem geometric_sum_bound {a : ℝ} (ha : 0 < a) :
    (1 - Real.exp (-a))⁻¹ ≤ 1 + a⁻¹ := by
  have hq : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  rw [← one_div (1 - Real.exp (-a))]
  apply (div_le_iff₀ (sub_pos.mpr hq)).2
  have h := Real.add_one_le_exp a
  rw [Real.exp_neg]
  field_simp [ha.ne', (Real.exp_pos a).ne']
  nlinarith

/-- The omitted Mangoldt series is nonnegative. Its bound keeps the cutoff's
exponential decay and also gives the uniform bound linear in the block index. -/
theorem truncation_gap (j : ℕ) (i : Fin (j + 1)) :
    let gap := centered (rounded j i) - sample j i
    0 ≤ gap ∧ gap ≤ 72 * (2 : ℝ) ^ j * (j + 1) * Real.exp (-((j : ℝ) + 1) ^ 2 / 2) ∧
      gap ≤ 72 * ((j : ℝ) + 1) := by
  dsimp only
  let N : ℝ := (2 : ℝ) ^ j
  let r : ℝ := rounded j i
  let H : ℕ := 2 * 2 ^ j * (j + 1) ^ 2
  let q := Real.exp (-1 / (8 * N))
  let f (n : ℕ) := ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / r)
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hN0 : 0 < N := by linarith
  have hr : N ≤ r ∧ r ≤ 2 * N := by
    dsimp [N, r]
    obtain ⟨hl, hu, _⟩ := rounded_interval_error j i
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hr0 : 0 < r := hN0.trans_le hr.1
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hGeom := hasSum_geometric_of_lt_one hq0 hq
  have hf0 (n : ℕ) : 0 ≤ f n :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
  have hcompare (n : ℕ) : -(n : ℝ) / r ≤ -(n : ℝ) / (2 * N) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr0 hr.2
  have hf : Summable f := (hGeom.summable.mul_left (Real.log N + 8)).of_nonneg_of_le
    hf0 (fun n => calc
      f n ≤ ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / (4 * N)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) ArithmeticFunction.vonMangoldt_nonneg
        refine (hcompare n).trans ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      _ ≤ _ := geometric_majorant hN n)
  have hsum : (∑ n ∈ Finset.range (H + 1), f n) = ∑ n ∈ Finset.Icc 1 H, f n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff] at *
      exact hn.2
    · intro n hn hn'
      have hn0 : n = 0 := by
        simp only [Finset.mem_Icc, Finset.mem_range] at hn hn'
        omega
      simp [hn0, f]
  have hgap : centered (rounded j i) - sample j i = ∑' n, f (n + (H + 1)) := by
    change (∑' n, f n) - r - ((∑ n ∈ Finset.Icc 1 H, f n) - r) = _
    rw [← hf.sum_add_tsum_nat_add (H + 1), hsum]
    ring
  let e := Real.exp (-((j : ℝ) + 1) ^ 2 / 2)
  have htail (n : ℕ) : f (n + (H + 1)) ≤ (e * (Real.log N + 8)) * q ^ n := by
    let k := n + (H + 1)
    have hk : (2 * N * ((j : ℝ) + 1) ^ 2) ≤ (k : ℝ) := by
      have hH : (H : ℝ) = 2 * N * ((j : ℝ) + 1) ^ 2 := by simp [H, N]
      rw [← hH]
      exact_mod_cast (show H ≤ k by dsimp [k]; omega)
    have hexponent : -(k : ℝ) / (4 * N) ≤ -((j : ℝ) + 1) ^ 2 / 2 := by
      apply (div_le_iff₀ (show 0 < 4 * N by positivity)).mpr
      nlinarith
    have hsplit : Real.exp (-(k : ℝ) / (2 * N)) =
        Real.exp (-(k : ℝ) / (4 * N)) * Real.exp (-(k : ℝ) / (4 * N)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      f k ≤ ArithmeticFunction.vonMangoldt k * Real.exp (-(k : ℝ) / (2 * N)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hcompare k)) ArithmeticFunction.vonMangoldt_nonneg
      _ = Real.exp (-(k : ℝ) / (4 * N)) *
          (ArithmeticFunction.vonMangoldt k * Real.exp (-(k : ℝ) / (4 * N))) := by
        rw [hsplit]
        ring
      _ ≤ e * ((Real.log N + 8) * q ^ k) :=
        mul_le_mul (Real.exp_le_exp.mpr hexponent) (geometric_majorant hN k)
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq0 hq.le (show n ≤ k by dsimp [k]; omega))
          (mul_nonneg (Real.exp_pos _).le (by linarith [Real.log_nonneg hN]))
  have htailSummable : Summable (fun n => f (n + (H + 1))) :=
    (summable_nat_add_iff (H + 1)).2 hf
  have htailBound : (∑' n, f (n + (H + 1))) ≤ e * (Real.log N + 8) * (1 + 8 * N) := by
    calc
      _ ≤ ∑' n, (e * (Real.log N + 8)) * q ^ n :=
        htailSummable.tsum_le_tsum htail (hGeom.summable.mul_left _)
      _ = (e * (Real.log N + 8)) * (1 - q)⁻¹ := by rw [tsum_mul_left, hGeom.tsum_eq]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (by
          linarith [Real.log_nonneg hN]))
        have h := geometric_sum_bound (a := 1 / (8 * N)) (by positivity)
        dsimp [q]
        simpa only [neg_div, one_div, inv_inv] using h
  have hlog : Real.log N ≤ j := by
    rw [show N = (2 : ℝ) ^ j by rfl, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j)
  have hbound : e * (Real.log N + 8) * (1 + 8 * N) ≤ 72 * N * (j + 1) * e := by
    have ha : Real.log N + 8 ≤ 8 * (j + 1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hb : 1 + 8 * N ≤ 9 * N := by linarith
    have he : 0 ≤ e := (Real.exp_pos _).le
    calc
      _ ≤ (e * (8 * (j + 1))) * (9 * N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha he) hb (by positivity) (by positivity)
      _ = _ := by ring
  have hdecay : N * e ≤ 1 := by
    have hquad : (j : ℝ) ≤ ((j : ℝ) + 1) ^ 2 / 2 := by nlinarith [sq_nonneg (j : ℝ)]
    dsimp [e]
    rw [← Real.exp_log hN0, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  rw [hgap]
  refine ⟨tsum_nonneg (fun n => hf0 _), htailBound.trans hbound, ?_⟩
  calc
    _ ≤ 72 * N * (j + 1) * e := htailBound.trans hbound
    _ = (72 * (j + 1)) * (N * e) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hdecay

end D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.Rounding
