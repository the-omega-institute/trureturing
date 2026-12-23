/- GID: D5/S3/Observer/Hilbert/BalazardFilteredGram
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/BalazardFilteredGram
   mirror-E: none(waiver:universal-quadratic-inequality)
   anchors: []
   utility: none
   digest: A finite backward filter bounds the literal Balazard Gram by sixty-four fifteenths. -/

module

public import D5.S3.Observer.Hilbert.BalazardFiniteGram
public import D5.S3.Observer.Hilbert.BalazardFiniteFactorization
public import Lean.Elab.Tactic.Omega

/-! The literal logarithmic Gram bound from a complete finite filter budget. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.BalazardFilteredGram

open Set MeasureTheory Finset intervalIntegral
open D5.S3.Observer.Hilbert.BalazardFiniteGram
open scoped BigOperators

private def twoLower (n : ℝ) : ℝ := 1 / n + 1 / (6 * n ^ 3)
private def twoUpper (n : ℝ) : ℝ :=
  twoLower n + 1 / (15 * n ^ 3 * (n ^ 2 - 1))

private theorem eta_two_term_bounds (n : ℝ) (hn : 2 ≤ n) :
    twoLower n ≤ eta n ∧ eta n ≤ twoUpper n := by
  obtain ⟨hl, hu⟩ := eta_four_term_bounds n hn
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n ^ 2 - 1 := by nlinarith
  have hid : twoUpper n - upperFour n =
      (39 * n ^ 2 + 17) / (1260 * n ^ 7 * (n ^ 2 - 1)) := by
    unfold twoUpper twoLower upperFour
      lowerFour
    field_simp [ne_of_gt hn0, ne_of_gt hn2]
    ring
  have hpos : 0 ≤ (39 * n ^ 2 + 17) /
      (1260 * n ^ 7 * (n ^ 2 - 1)) := by positivity
  unfold lowerFour at hl
  constructor
  · unfold twoLower
    linarith [show (0 : ℝ) ≤ 1 / (15 * n ^ 5) + 1 / (28 * n ^ 7) by positivity]
  · linarith



private def finiteFilter (r : ℝ) (K : ℕ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range K, (-r) ^ k * e (n + k)

private def etaSeq (n : ℕ) : ℝ := eta (n : ℝ)


private theorem filter_start (r : ℝ) (K : ℕ) (e : ℕ → ℝ) (n : ℕ) :
    finiteFilter r (K + 1) e n = e n - r * finiteFilter r K e (n + 1) := by
  unfold finiteFilter
  rw [sum_range_succ']
  simp only [pow_zero, one_mul, add_zero]
  rw [mul_sum]
  have hs : (∑ k ∈ range K, (-r) ^ (k + 1) * e (n + (k + 1))) =
      -(∑ k ∈ range K, r * ((-r) ^ k * e (n + 1 + k))) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [pow_succ]
    simp only [Nat.add_assoc, Nat.add_comm 1 k]
    ring
  rw [hs]
  ring

private theorem filter_split (r : ℝ) (K L : ℕ) (e : ℕ → ℝ) (n : ℕ) :
    finiteFilter r (K + L) e n = finiteFilter r K e n +
      (-r) ^ K * finiteFilter r L e (n + K) := by
  unfold finiteFilter
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [pow_add]
  simp only [Nat.add_assoc]
  ring

private theorem filter_bounds (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (e : ℕ → ℝ) (he0 : ∀ n, 1 ≤ n → 0 ≤ e n)
    (he1 : ∀ n, 1 ≤ n → e (n + 1) ≤ e n)
    (K n : ℕ) (hn : 1 ≤ n) :
    0 ≤ finiteFilter r K e n ∧ finiteFilter r K e n ≤ e n := by
  induction K generalizing n with
  | zero => simp [finiteFilter, he0 n hn]
  | succ K ih =>
    rw [filter_start]
    have hnext := ih (n + 1) (by omega)
    have hprod0 := mul_nonneg hr0 hnext.1
    have hprod1 := mul_le_mul_of_nonneg_left hnext.2 hr0
    have hprod2 := mul_le_mul_of_nonneg_right hr1 (he0 (n + 1) (by omega))
    constructor <;> linarith [he1 n hn]

private theorem etaSeq_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ etaSeq n := by
  exact eta_nonneg (n : ℝ) (by exact_mod_cast hn)

private theorem etaSeq_decreasing (n : ℕ) (hn : 1 ≤ n) :
    etaSeq (n + 1) ≤ etaSeq n := by
  simpa only [etaSeq, Nat.cast_add, Nat.cast_one] using
    eta_antitone_step (n : ℝ) (by exact_mod_cast hn)

private theorem literal_filter_bounds (K n : ℕ) (hn : 1 ≤ n) :
    0 ≤ finiteFilter (3 / 5) K etaSeq n ∧
      finiteFilter (3 / 5) K etaSeq n ≤ etaSeq n :=
  filter_bounds (3 / 5) (by norm_num) (by norm_num) etaSeq
    etaSeq_nonneg etaSeq_decreasing K n hn



private def directedLower (n K : ℕ) : ℝ :=
  ∑ k ∈ range K, (-(3 / 5 : ℝ)) ^ k *
    (if k % 2 = 0 then lowerFour ((n : ℝ) + k) else upperFour ((n : ℝ) + k))

private def directedUpper (n K : ℕ) : ℝ :=
  ∑ k ∈ range K, (-(3 / 5 : ℝ)) ^ k *
    (if k % 2 = 0 then upperFour ((n : ℝ) + k) else lowerFour ((n : ℝ) + k))


private theorem literal_first_le (n : ℕ) (hn : n = 1) :
    finiteFilter (3 / 5) 17 etaSeq n ≤
      2 * Real.log 2 - (3 / 5) * finiteFilter (3 / 5) 14 etaSeq 2 := by
  subst n
  have hs := filter_split (3 / 5) 14 2 etaSeq 2
  have ht := (literal_filter_bounds 2 16 (by norm_num)).1
  have hp : 0 ≤ (-(3 / 5 : ℝ)) ^ 14 := by norm_num
  have h16 : finiteFilter (3 / 5) 14 etaSeq 2 ≤
      finiteFilter (3 / 5) 16 etaSeq 2 := by
    norm_num only [show 14 + 2 = 16 from rfl, show 2 + 14 = 16 from rfl] at hs
    linarith [mul_nonneg hp ht]
  rw [show 17 = 16 + 1 from rfl, filter_start]
  simpa only [etaSeq, Nat.cast_one, eta_one] using
    sub_le_sub_left (mul_le_mul_of_nonneg_left h16 (by norm_num)) (etaSeq 1)

private theorem directed_literal_bounds (n K : ℕ) (hn : 2 ≤ n) :
    directedLower n K ≤ finiteFilter (3 / 5) K etaSeq n ∧
      finiteFilter (3 / 5) K etaSeq n ≤ directedUpper n K := by
  have hterm (k : ℕ) :
      (-(3 / 5 : ℝ)) ^ k *
          (if k % 2 = 0 then lowerFour ((n : ℝ) + k) else upperFour ((n : ℝ) + k)) ≤
        (-(3 / 5 : ℝ)) ^ k * etaSeq (n + k) ∧
      (-(3 / 5 : ℝ)) ^ k * etaSeq (n + k) ≤
        (-(3 / 5 : ℝ)) ^ k *
          (if k % 2 = 0 then upperFour ((n : ℝ) + k) else lowerFour ((n : ℝ) + k)) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨hl, hu⟩ := eta_four_term_bounds ((n : ℝ) + k)
      (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
    simp only [etaSeq, Nat.cast_add]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hp : 0 ≤ (-(3 / 5 : ℝ)) ^ k := by
        rw [neg_pow, neg_one_pow_eq_pow_mod_two, hk]
        positivity
      simp only [hk, ite_true]
      exact ⟨mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_left hu hp⟩
    · have hp : (-(3 / 5 : ℝ)) ^ k ≤ 0 := by
        rw [neg_pow, neg_one_pow_eq_pow_mod_two, hk]
        simp only [pow_one, neg_one_mul]
        exact neg_nonpos.mpr (by positivity)
      simp only [hk, show ¬ (1 : ℕ) = 0 by decide, ite_false]
      exact ⟨mul_le_mul_of_nonpos_left hu hp, mul_le_mul_of_nonpos_left hl hp⟩
  constructor
  · unfold directedLower finiteFilter
    exact sum_le_sum (fun k _ => (hterm k).1)
  · unfold directedUpper finiteFilter
    exact sum_le_sum (fun k _ => (hterm k).2)



private theorem sole_head_certificate :
    2 * (6931471808 / 10000000000 : ℝ) - (3 / 5) * directedLower 2 14 <
      115762 / 100000 := by
  norm_num [directedLower, lowerFour, upperFour, sum_range_succ]

private theorem sole_head_bound :
    finiteFilter (3 / 5) 17 etaSeq 1 ≤ (115762 / 100000 : ℝ) := by
  have hf := literal_first_le 1 rfl
  have hd := (directed_literal_bounds 2 14 (by norm_num)).1
  have hl := Real.log_two_lt_d9
  have hc := sole_head_certificate
  norm_num at hl
  linarith


private def pairedBarrier (n : ℝ) : ℝ :=
  5 / (8 * n - 3) - 1 / (48 * n ^ 3)

private theorem filter_two_step (r : ℝ) (K : ℕ) (e : ℕ → ℝ) (n : ℕ) :
    finiteFilter r (K + 2) e n = e n - r * e (n + 1) +
      r ^ 2 * finiteFilter r K e (n + 2) := by
  rw [show K + 2 = (K + 1) + 1 by omega, filter_start, filter_start]
  simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl]
  ring

private theorem filter_nonneg_of_pairs (r : ℝ) (e : ℕ → ℝ)
    (he0 : ∀ n, 2 ≤ n → 0 ≤ e n)
    (hepair : ∀ n, 2 ≤ n → 0 ≤ e n - r * e (n + 1))
    (K : ℕ) : ∀ n, 2 ≤ n → 0 ≤ finiteFilter r K e n := by
  induction K using Nat.twoStepInduction with
  | zero =>
    intro n hn
    simp [finiteFilter]
  | one =>
    intro n hn
    simpa [finiteFilter] using he0 n hn
  | more K ih _ =>
    intro n hn
    rw [filter_two_step]
    exact add_nonneg (hepair n hn)
      (mul_nonneg (sq_nonneg r) (ih (n + 2) (by omega)))

private theorem reciprocal_cube_comparison (n : ℝ) (hn : 2 ≤ n) :
    1 / (n + 1) ^ 3 ≤ 1 / (n ^ 2 * (n + 1)) := by
  have hn0 : 0 < n := by linarith
  have hp : 0 < n + 1 := by linarith
  apply (div_le_div_iff₀ (pow_pos hp 3) (mul_pos (sq_pos_of_pos hn0) hp)).2
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * n + 1) hp.le]

private theorem pairedBarrier_lower (n : ℝ) (hn : 2 ≤ n) :
    5 / (8 * n) ≤ pairedBarrier n := by
  have hn0 : 0 < n := by linarith
  have ha : 0 < 8 * n - 3 := by linarith
  have hid : pairedBarrier n - 5 / (8 * n) =
      (90 * n ^ 2 - 8 * n + 3) / (48 * n ^ 3 * (8 * n - 3)) := by
    unfold pairedBarrier
    field_simp [ne_of_gt hn0, ne_of_gt ha]
    ring
  have hnum : 0 ≤ 90 * n ^ 2 - 8 * n + 3 := by
    nlinarith [sq_nonneg (n - 1)]
  have hpos : 0 ≤ (90 * n ^ 2 - 8 * n + 3) /
      (48 * n ^ 3 * (8 * n - 3)) := by positivity
  linarith

private theorem pairedBarrier_shift (n t : ℝ) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    pairedBarrier (n + t) ≤ pairedBarrier n := by
  have hn0 : 0 < n := by linarith
  have hnt : 0 < n + t := by linarith
  have hden : 0 < 8 * (n + t) - 3 := by linarith
  calc
    pairedBarrier (n + t) ≤ 5 / (8 * (n + t) - 3) := by
      unfold pairedBarrier
      exact sub_le_self _ (by positivity)
    _ ≤ 5 / (8 * n) := by
      apply (div_le_div_iff₀ hden (by positivity : 0 < 8 * n)).2
      nlinarith
    _ ≤ pairedBarrier n := pairedBarrier_lower n hn

private theorem pairedBarrier_residual_nonneg (n : ℝ) (hn : 2 ≤ n) :
    0 ≤ pairedBarrier n + (3 / 5) * pairedBarrier (n + 1) - eta n := by
  have hu := (eta_two_term_bounds n hn).2
  have hn0 : 0 < n := by linarith
  have hm : 0 < n - 1 := by linarith
  have hp : 0 < n + 1 := by linarith
  have ha : 0 < 8 * n - 3 := by linarith
  have hb : 0 < 8 * n + 5 := by linarith
  have hn2 : n ^ 2 - 1 ≠ 0 := by nlinarith
  have hx : 0 ≤ n - 2 := by linarith
  have hrecip := reciprocal_cube_comparison n hn
  have hid : 5 / (8 * n - 3) + (3 / 5) * (5 / (8 * (n + 1) - 3)) -
      twoUpper n - 1 / (48 * n ^ 3) - (3 / 5) / (48 * n ^ 2 * (n + 1)) =
      (528 * (n - 2) ^ 4 + 3648 * (n - 2) ^ 3 +
        8240 * (n - 2) ^ 2 + 6499 * (n - 2) + 339) /
        (240 * n ^ 3 * (n - 1) * (n + 1) * (8 * n - 3) * (8 * n + 5)) := by
    unfold twoUpper twoLower
    rw [show 8 * (n + 1) - 3 = 8 * n + 5 by ring]
    field_simp [ne_of_gt hn0, ne_of_gt hm, ne_of_gt hp,
      ne_of_gt ha, ne_of_gt hb, hn2]
    ring
  have hpoly : 0 ≤ (528 * (n - 2) ^ 4 + 3648 * (n - 2) ^ 3 +
      8240 * (n - 2) ^ 2 + 6499 * (n - 2) + 339) /
      (240 * n ^ 3 * (n - 1) * (n + 1) * (8 * n - 3) * (8 * n + 5)) := by
    positivity
  have hcorrection : (3 / 5 : ℝ) * (1 / (48 * (n + 1) ^ 3)) ≤
      (3 / 5) / (48 * n ^ 2 * (n + 1)) := by
    calc
      _ = (1 / 80 : ℝ) * (1 / (n + 1) ^ 3) := by
        field_simp [ne_of_gt hp]
        <;> ring
      _ ≤ (1 / 80 : ℝ) * (1 / (n ^ 2 * (n + 1))) :=
        mul_le_mul_of_nonneg_left hrecip (by norm_num)
      _ = _ := by
        field_simp [ne_of_gt hn0, ne_of_gt hp]
        <;> ring
  unfold pairedBarrier
  linarith

private theorem pairedBarrier_residual_pair (n : ℝ) (hn : 2 ≤ n) :
    0 ≤ (pairedBarrier n + (3 / 5) * pairedBarrier (n + 1) - eta n) -
      (3 / 5) * (pairedBarrier (n + 1) + (3 / 5) * pairedBarrier (n + 2) -
        eta (n + 1)) := by
  have hu := (eta_two_term_bounds n hn).2
  have hl := (eta_two_term_bounds (n + 1) (by linarith)).1
  have hn0 : 0 < n := by linarith
  have hm : 0 < n - 1 := by linarith
  have hp : 0 < n + 1 := by linarith
  have hp2 : 0 < n + 2 := by linarith
  have ha : 0 < 8 * n - 3 := by linarith
  have hc : 0 < 8 * n + 13 := by linarith
  have hn2 : n ^ 2 - 1 ≠ 0 := by nlinarith
  have hx : 0 ≤ n - 2 := by linarith
  have hid : 5 / (8 * n - 3) - (3 / 5 : ℝ) ^ 2 * (5 / (8 * (n + 2) - 3)) -
      twoUpper n + (3 / 5) * twoLower (n + 1) - 1 / (48 * n ^ 3) =
      (96 * (n - 2) ^ 6 + 2976 * (n - 2) ^ 5 + 22595 * (n - 2) ^ 4 +
        73158 * (n - 2) ^ 3 + 109468 * (n - 2) ^ 2 + 63426 * (n - 2) + 681) /
        (240 * n ^ 3 * (n - 1) * (n + 1) ^ 3 * (8 * n - 3) * (8 * n + 13)) := by
    unfold twoUpper twoLower
    rw [show 8 * (n + 2) - 3 = 8 * n + 13 by ring]
    field_simp [ne_of_gt hn0, ne_of_gt hm, ne_of_gt hp,
      ne_of_gt ha, ne_of_gt hc, hn2]
    ring
  have hpoly : 0 ≤ (96 * (n - 2) ^ 6 + 2976 * (n - 2) ^ 5 + 22595 * (n - 2) ^ 4 +
      73158 * (n - 2) ^ 3 + 109468 * (n - 2) ^ 2 + 63426 * (n - 2) + 681) /
      (240 * n ^ 3 * (n - 1) * (n + 1) ^ 3 * (8 * n - 3) * (8 * n + 13)) := by
    positivity
  have hdiscard : 0 ≤ (3 / 5 : ℝ) ^ 2 * (1 / (48 * (n + 2) ^ 3)) := by
    positivity
  unfold pairedBarrier
  linarith


private def commonEndpointFilter (M : ℕ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  finiteFilter (3 / 5) (M + 18 - n) e n

private theorem commonEndpointFilter_recurrence (M : ℕ) (e : ℕ → ℝ)
    (j : ℕ) (hj : j ∈ range M) :
    commonEndpointFilter M e (j + 1) +
        (3 / 5 : ℝ) * commonEndpointFilter M e (j + 2) = e (j + 1) := by
  have hjM : j < M := mem_range.mp hj
  have hlen : M + 18 - (j + 1) = (M + 18 - (j + 2)) + 1 := by omega
  dsimp [commonEndpointFilter]
  rw [hlen, filter_start]
  have harg : j + 1 + 1 = j + 2 := by omega
  rw [harg]
  ring

private def pairedError (n : ℕ) : ℝ :=
  pairedBarrier (n : ℝ) + (3 / 5) * pairedBarrier ((n : ℝ) + 1) - etaSeq n

private theorem pairedError_filter_nonneg (K n : ℕ) (hn : 2 ≤ n) :
    0 ≤ finiteFilter (3 / 5) K pairedError n := by
  apply filter_nonneg_of_pairs (3 / 5) pairedError ?_ ?_ K n hn
  · intro j hj
    have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
    simpa only [pairedError, etaSeq] using pairedBarrier_residual_nonneg (j : ℝ) hjR
  · intro j hj
    have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
    simpa only [pairedError, etaSeq, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using
      pairedBarrier_residual_pair (j : ℝ) hjR

private theorem paired_filter_identity (K n : ℕ) :
    finiteFilter (3 / 5) K etaSeq n = pairedBarrier n -
      (-(3 / 5 : ℝ)) ^ K * pairedBarrier (n + K) -
        finiteFilter (3 / 5) K pairedError n := by
  induction K generalizing n with
  | zero => simp [finiteFilter]
  | succ K ih =>
    rw [filter_start, filter_start, ih (n + 1)]
    simp only [pairedError, etaSeq, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [show (n : ℝ) + 1 + (K : ℝ) = (n : ℝ) + ((K : ℝ) + 1) by ring]
    ring

private theorem pairedBarrier_nonneg (n : ℝ) (hn : 2 ≤ n) :
    0 ≤ pairedBarrier n := by
  have hh := pairedBarrier_lower n hn
  have : 0 ≤ (5 : ℝ) / (8 * n) := by positivity
  linarith

private theorem fixed_filter_tail (n : ℕ) (hn : 2 ≤ n) :
    finiteFilter (3 / 5) 17 etaSeq n ≤
      (5001 / 5000 : ℝ) * pairedBarrier n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hid := paired_filter_identity 17 n
  have he := pairedError_filter_nonneg 17 n hn
  have hs : pairedBarrier (n + 17) ≤ pairedBarrier n := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      pairedBarrier_shift (n : ℝ) 17 hnR (by norm_num)
  have hp0 := pairedBarrier_nonneg (n : ℝ) hnR
  have hpow : (3 / 5 : ℝ) ^ 17 ≤ 1 / 5000 := by norm_num
  have hp := mul_le_mul_of_nonneg_left hs
    (by positivity : (0 : ℝ) ≤ (3 / 5) ^ 17)
  have hb := mul_le_mul_of_nonneg_right hpow hp0
  norm_num only [show (-(3 / 5 : ℝ)) ^ 17 = -(3 / 5 : ℝ) ^ 17 by norm_num] at hid
  nlinarith

private theorem filter_le_seventeen (K n : ℕ) (hK : 17 ≤ K) (hn : 1 ≤ n) :
    finiteFilter (3 / 5) K etaSeq n ≤ finiteFilter (3 / 5) 17 etaSeq n := by
  have hs := filter_split (3 / 5) 17 (K - 17) etaSeq n
  rw [Nat.add_sub_of_le hK] at hs
  have ht := (literal_filter_bounds (K - 17) (n + 17) (by omega)).1
  have hp : (-(3 / 5 : ℝ)) ^ 17 ≤ 0 := by norm_num
  linarith [mul_nonpos_of_nonpos_of_nonneg hp ht]

private theorem commonEndpointFilter_le_fixed (M n : ℕ)
    (hn : 1 ≤ n) (hnM : n ≤ M + 1) :
    commonEndpointFilter M etaSeq n ≤ finiteFilter (3 / 5) 17 etaSeq n := by
  exact filter_le_seventeen (M + 18 - n) n (by omega) hn

private def tailPotential (x : ℝ) : ℝ :=
  1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)

private theorem tailPotential_step (x : ℝ) (hx : 0 < x) :
    1 / x ^ 2 ≤ tailPotential x - tailPotential (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hid : tailPotential x - tailPotential (x + 1) - 1 / x ^ 2 =
      1 / (6 * x ^ 3 * (x + 1) ^ 3) := by
    unfold tailPotential
    field_simp [ne_of_gt hx, ne_of_gt hx1]
    ring
  have hpos : 0 ≤ 1 / (6 * x ^ 3 * (x + 1) ^ 3) := by positivity
  linarith

private def adjustedPotential (n : ℝ) : ℝ :=
  (25 / 64) * tailPotential (n - 3 / 8) - 1 / (144 * n ^ 3)

private theorem pairedBarrier_square_saving (n : ℝ) (hn : 2 ≤ n) :
    pairedBarrier n ^ 2 + 1 / (48 * n ^ 4) ≤ (5 / (8 * n - 3)) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have ha : 0 < 8 * n - 3 := by linarith
  have hx : 0 ≤ n - 2 := by linarith
  have hid : (5 / (8 * n - 3)) ^ 2 - pairedBarrier n ^ 2 -
      1 / (48 * n ^ 4) =
      (96 * (n - 2) ^ 3 + 720 * (n - 2) ^ 2 + 1720 * (n - 2) + 1331) /
        (2304 * n ^ 6 * (8 * n - 3)) := by
    unfold pairedBarrier
    field_simp [ne_of_gt hn0, ne_of_gt ha]
    ring
  have hpos : 0 ≤
      (96 * (n - 2) ^ 3 + 720 * (n - 2) ^ 2 + 1720 * (n - 2) + 1331) /
        (2304 * n ^ 6 * (8 * n - 3)) := by positivity
  linarith

private theorem reciprocal_cube_drop (n : ℝ) (hn : 2 ≤ n) :
    (1 / 3 : ℝ) * (1 / n ^ 3 - 1 / (n + 1) ^ 3) ≤ 1 / n ^ 4 := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n + 1 := by linarith
  have hid : 1 / n ^ 4 -
      (1 / 3 : ℝ) * (1 / n ^ 3 - 1 / (n + 1) ^ 3) =
      (6 * n ^ 2 + 8 * n + 3) / (3 * n ^ 4 * (n + 1) ^ 3) := by
    field_simp [ne_of_gt hn0, ne_of_gt hn1]
    ring
  have hpos : 0 ≤ (6 * n ^ 2 + 8 * n + 3) /
      (3 * n ^ 4 * (n + 1) ^ 3) := by positivity
  linarith

private theorem adjustedPotential_step (n : ℝ) (hn : 3 ≤ n) :
    pairedBarrier n ^ 2 ≤ adjustedPotential n - adjustedPotential (n + 1) := by
  have ht : 0 < n - 3 / 8 := by linarith
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n + 1 := by linarith
  have ha : 0 < 8 * n - 3 := by linarith
  have hf := tailPotential_step (n - 3 / 8) ht
  have hs := pairedBarrier_square_saving n (by linarith)
  have hc := reciprocal_cube_drop n (by linarith)
  have harg : n - 3 / 8 + 1 = (n + 1) - 3 / 8 := by ring
  rw [harg] at hf
  have hscale : (25 / 64 : ℝ) * (1 / (n - 3 / 8) ^ 2) =
      (5 / (8 * n - 3)) ^ 2 := by
    field_simp [ne_of_gt ht, ne_of_gt ha]
    ring
  have hf' := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 25 / 64)
  rw [hscale] at hf'
  have hsplit : 1 / (144 * n ^ 3) - 1 / (144 * (n + 1) ^ 3) =
      (1 / 144 : ℝ) * (1 / n ^ 3 - 1 / (n + 1) ^ 3) := by
    field_simp [ne_of_gt hn0, ne_of_gt hn1]
  have hc' : 1 / (144 * n ^ 3) - 1 / (144 * (n + 1) ^ 3) ≤
      1 / (48 * n ^ 4) := by
    rw [hsplit]
    have hh := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 / 48)
    convert hh using 1 <;>
      field_simp [ne_of_gt hn0, ne_of_gt hn1] <;> ring
  unfold adjustedPotential
  linarith

private theorem adjustedPotential_nonneg (n : ℝ) (hn : 3 ≤ n) :
    0 ≤ adjustedPotential n := by
  have hn0 : 0 < n := by linarith
  have ht : 0 < n - 3 / 8 := by linarith
  have hn3 : n ≤ n ^ 3 := by
    have hn2 : 0 ≤ n ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg hn0.le hn2]
  have hfrac : 1 / (144 * n ^ 3) ≤ (25 / 64 : ℝ) / (n - 3 / 8) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 144 * n ^ 3) ht).2
    nlinarith
  have hfrac' : 1 / (144 * n ^ 3) ≤ (25 / 64 : ℝ) * (1 / (n - 3 / 8)) := by
    simpa only [div_eq_mul_inv, mul_one, one_mul] using hfrac
  have hsecond : 0 ≤ 1 / (2 * (n - 3 / 8) ^ 2) := by positivity
  have hthird : 0 ≤ 1 / (6 * (n - 3 / 8) ^ 3) := by positivity
  unfold adjustedPotential tailPotential
  linarith

private theorem pairedBarrier_tail_sum (K : ℕ) :
    (∑ j ∈ range K, pairedBarrier ((j : ℝ) + 3) ^ 2) ≤
      adjustedPotential 3 - adjustedPotential ((K : ℝ) + 3) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hs := adjustedPotential_step ((K : ℝ) + 3) (by linarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K])
    have harg : (K : ℝ) + 3 + 1 = (K : ℝ) + 1 + 3 := by ring
    rw [harg] at hs
    push_cast
    linarith

private theorem pairedBarrier_sum_from_two (K : ℕ) :
    (∑ j ∈ range K, pairedBarrier ((j : ℝ) + 2) ^ 2) ≤
      (75334796981 / 230784712704 : ℝ) := by
  have hv : pairedBarrier 2 ^ 2 + adjustedPotential 3 =
      (75334796981 / 230784712704 : ℝ) := by
    norm_num [pairedBarrier, adjustedPotential, tailPotential]
  cases K with
  | zero => norm_num
  | succ K =>
    rw [sum_range_succ']
    have ht := pairedBarrier_tail_sum K
    have hp := adjustedPotential_nonneg ((K : ℝ) + 3) (by linarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K])
    have heq : (∑ j ∈ range K, pairedBarrier (((j + 1 : ℕ) : ℝ) + 2) ^ 2) =
        ∑ j ∈ range K, pairedBarrier ((j : ℝ) + 3) ^ 2 := by
      apply sum_congr rfl
      intro j _
      norm_num only [Nat.cast_add, Nat.cast_one]
      congr 2
      ring
    rw [heq]
    norm_num only [Nat.cast_zero, zero_add]
    linarith

private theorem fixed_filter_square_budget (M : ℕ) :
    (3 / 5 : ℝ) *
      (∑ j ∈ range (M + 1), (finiteFilter (3 / 5) 17 etaSeq (j + 1)) ^ 2) ≤ 1 := by
  have hh0 := (literal_filter_bounds 17 1 (by norm_num)).1
  have hh := (sq_le_sq₀ hh0 (by norm_num : (0 : ℝ) ≤ 115762 / 100000)).2
    sole_head_bound
  have ht : (∑ j ∈ range M, (finiteFilter (3 / 5) 17 etaSeq (j + 2)) ^ 2) ≤
      (5001 / 5000 : ℝ) ^ 2 * (75334796981 / 230784712704) := by
    have hpoint : (∑ j ∈ range M, (finiteFilter (3 / 5) 17 etaSeq (j + 2)) ^ 2) ≤
        (5001 / 5000 : ℝ) ^ 2 *
          ∑ j ∈ range M, pairedBarrier ((j : ℝ) + 2) ^ 2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      have h0 := (literal_filter_bounds 17 (j + 2) (by omega)).1
      have hu := fixed_filter_tail (j + 2) (by omega)
      have hp := pairedBarrier_nonneg ((j : ℝ) + 2) (by linarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j])
      have hs := (sq_le_sq₀ h0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5001 / 5000)
        (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hp))).2 hu
      simpa only [mul_pow, Nat.cast_add, Nat.cast_ofNat] using hs
    exact hpoint.trans (mul_le_mul_of_nonneg_left (pairedBarrier_sum_from_two M)
      (sq_nonneg (5001 / 5000 : ℝ)))
  rw [sum_range_succ']
  have heq : (∑ j ∈ range M, (finiteFilter (3 / 5) 17 etaSeq (j + 1 + 1)) ^ 2) =
      ∑ j ∈ range M, (finiteFilter (3 / 5) 17 etaSeq (j + 2)) ^ 2 := by
    simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl]
  rw [heq]
  norm_num only [zero_add]
  have hbudget : (3 / 5 : ℝ) *
      ((115762 / 100000) ^ 2 +
        (5001 / 5000) ^ 2 * (75334796981 / 230784712704)) ≤ 1 := by norm_num
  linarith

private theorem commonEndpointFilter_square_budget (M : ℕ) :
    (3 / 5 : ℝ) * (∑ j ∈ range (M + 1),
      commonEndpointFilter M etaSeq (j + 1) ^ 2) ≤ 1 := by
  have hpoint : (∑ j ∈ range (M + 1),
      commonEndpointFilter M etaSeq (j + 1) ^ 2) ≤
      ∑ j ∈ range (M + 1), (finiteFilter (3 / 5) 17 etaSeq (j + 1)) ^ 2 := by
    apply sum_le_sum
    intro j hj
    have hjM : j < M + 1 := mem_range.mp hj
    have h0 := (literal_filter_bounds (M + 18 - (j + 1)) (j + 1) (by omega)).1
    have h1 := (literal_filter_bounds 17 (j + 1) (by omega)).1
    exact (sq_le_sq₀ h0 h1).2
      (commonEndpointFilter_le_fixed M (j + 1) (by omega) (by omega))
  exact (mul_le_mul_of_nonneg_left hpoint (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans
    (fixed_filter_square_budget M)

/-- The logarithmic Balazard rank-one correction plus the full Dirichlet
difference energy is bounded by 64/15 times the coefficient energy. -/
theorem balazard_gram_le_sixtyfour_fifteenths (M : ℕ) (z : ℕ → ℂ)
    (hzero : z 0 = 0) (hend : z (M + 1) = 0) :
    (∑ j ∈ range (M + 1), ‖z (j + 1) - z j‖ ^ 2) +
        ‖∑ j ∈ range M, (eta ((j : ℝ) + 1) : ℂ) * z (j + 1)‖ ^ 2 ≤
      (64 / 15 : ℝ) * ∑ j ∈ range M, ‖z (j + 1)‖ ^ 2 := by
  simpa only [etaSeq, Nat.cast_add, Nat.cast_one] using
    D5.S3.Observer.Hilbert.BalazardFiniteFactorization.gram_le_sixtyfour_fifteenths_of_recurrence
      M etaSeq (commonEndpointFilter M etaSeq)
      (commonEndpointFilter_recurrence M etaSeq) (commonEndpointFilter_square_budget M)
      z hzero hend

end D5.S3.Observer.Hilbert.BalazardFilteredGram
