/- GID: D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/Buchweitz/Profile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cap multiplicities for a prescribed signed excess profile and a nonpositive tail. -/
import D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Prescribed excess profiles

Inverse finite differences give decreasing widths. Taking the conjugate
partition gives cap heights whose truncated squares realize the profile.
The tail bound controls all orders past the last prescribed index.
-/

set_option autoImplicit false

namespace D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile

open Finset
open scoped Pointwise BigOperators

/-- A common multiple of every odd denominator from 3 to 2N-1. -/
private def commonMultiple (N : ℕ) : ℤ := (Nat.factorial (2 * N) : ℤ)

private theorem commonMultiple_ge_three {N : ℕ} (hN : 2 ≤ N) :
    3 ≤ commonMultiple N := by
  have h := Nat.factorial_le (m := 3) (n := 2 * N) (by omega)
  have h3 : Nat.factorial 3 = 6 := rfl
  rw [h3] at h
  unfold commonMultiple
  omega

private theorem commonMultiple_dvd {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    2 * (n : ℤ) - 1 ∣ commonMultiple N := by
  have h : 2 * n - 1 ∣ Nat.factorial (2 * N) :=
    Nat.dvd_factorial (by omega) (by omega)
  have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  rw [← hcast, commonMultiple, Int.natCast_dvd_natCast]
  exact h

/-- The complement of the target indicator, with the initial index forced on. -/
private def missing (T : ℕ → Bool) (n : ℕ) : ℤ :=
  if n = 1 ∨ T n = true then 0 else 1

private theorem missing_bounds (T : ℕ → Bool) (n : ℕ) :
    0 ≤ missing T n ∧ missing T n ≤ 1 := by
  unfold missing
  split <;> omega

/-- The desired signed profile at indices 1 through N. -/
private def target (N : ℕ) (T : ℕ → Bool) (n : ℕ) : ℤ :=
  1 - commonMultiple N * missing T n

private def delta (N : ℕ) (T : ℕ → Bool) (n : ℕ) : ℤ :=
  target N T n - target N T (n - 1)

def slope (N : ℕ) : ℤ := 2 + 2 * (N : ℤ) * commonMultiple N

/-- W n is the number of caps at least n, for 2 ≤ n ≤ N.
It is zero outside this interval, in particular at N+1. -/
def W (N : ℕ) (T : ℕ → Bool) (n : ℕ) : ℤ :=
  if 2 ≤ n ∧ n ≤ N then
    (2 * (N : ℤ) * commonMultiple N + delta N T n) / (2 * (n : ℤ) - 1) - 1
  else 0

private theorem W_zero {N n : ℕ} (T : ℕ → Bool) (hn : N < n) :
    W N T n = 0 := by
  simp [W, show ¬ n ≤ N by omega]

/-- The numerator in the inverse difference formula is exactly divisible. -/
private theorem numerator_dvd {N n : ℕ} (T : ℕ → Bool) (hn : 2 ≤ n) (hnN : n ≤ N) :
    2 * (n : ℤ) - 1 ∣ 2 * (N : ℤ) * commonMultiple N + delta N T n := by
  obtain ⟨k, hk⟩ := commonMultiple_dvd hn hnN
  refine ⟨k * (2 * (N : ℤ) - missing T n + missing T (n - 1)), ?_⟩
  unfold delta target
  rw [hk]
  ring

private theorem W_exact {N n : ℕ} (T : ℕ → Bool) (hn : 2 ≤ n) (hnN : n ≤ N) :
    (2 * (n : ℤ) - 1) * (W N T n + 1) =
      2 * (N : ℤ) * commonMultiple N + delta N T n := by
  simp [W, hn, hnN, Int.mul_ediv_cancel' (numerator_dvd T hn hnN)]

private theorem delta_bounds {N : ℕ} (hN : 2 ≤ N) (T : ℕ → Bool) (n : ℕ) :
    -commonMultiple N ≤ delta N T n ∧ delta N T n ≤ commonMultiple N := by
  have hm := commonMultiple_ge_three hN
  have ha := missing_bounds T n
  have hb := missing_bounds T (n - 1)
  unfold delta target
  constructor <;> nlinarith

private theorem W_lower {N n : ℕ} (T : ℕ → Bool) (hn : 2 ≤ n) (hnN : n ≤ N) :
    commonMultiple N ≤ W N T n + 1 := by
  have hN : 2 ≤ N := hn.trans hnN
  have hM := commonMultiple_ge_three hN
  have h := (delta_bounds hN T n).1
  have hexact := W_exact T hn hnN
  apply Int.le_of_mul_le_mul_left (a := 2 * (n : ℤ) - 1) _ (by omega)
  have hdiff : 0 ≤ ((N : ℤ) - n) * commonMultiple N :=
    mul_nonneg (by omega) (by omega)
  nlinarith

theorem W_nonneg {N n : ℕ} (T : ℕ → Bool) (hn : 2 ≤ n) :
    0 ≤ W N T n := by
  by_cases hnN : n ≤ N
  · have := W_lower T hn hnN
    have := commonMultiple_ge_three (hn.trans hnN)
    omega
  · rw [W_zero T (by omega)]

/-- Adjacent cap counts are ordered, also across the terminal zero. -/
private theorem W_nonincreasing {N n : ℕ} (T : ℕ → Bool) (hn : 2 ≤ n) :
    W N T (n + 1) ≤ W N T n := by
  by_cases hnN : n + 1 ≤ N
  · have hN : 2 ≤ N := by omega
    have hn' : n ≤ N := by omega
    have hns : 2 ≤ n + 1 := by omega
    have he := W_exact T hn hn'
    have hes := W_exact T hns hnN
    push_cast at hes
    have hl := (delta_bounds hN T n).1
    have hu := (delta_bounds hN T (n + 1)).2
    have hM := commonMultiple_ge_three hN
    have hlow : (2 * (N : ℤ) - 1) * commonMultiple N ≤
        (2 * (n : ℤ) - 1) * (W N T n + 1) := by linarith
    have hupp : (2 * (n : ℤ) + 1) * (W N T (n + 1) + 1) ≤
        (2 * (N : ℤ) + 1) * commonMultiple N := by linarith
    have ha : 0 < 2 * (n : ℤ) - 1 := by omega
    have hb : 0 < 2 * (n : ℤ) + 1 := by omega
    have hcross : (2 * (n : ℤ) - 1) * ((2 * (N : ℤ) + 1) * commonMultiple N) ≤
        (2 * (n : ℤ) + 1) * ((2 * (N : ℤ) - 1) * commonMultiple N) := by
      have hd : 0 ≤ ((N : ℤ) - n) * commonMultiple N :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    have hchain := (mul_le_mul_of_nonneg_left hupp ha.le).trans
      (hcross.trans (mul_le_mul_of_nonneg_left hlow hb.le))
    have hprod : 0 < (2 * (n : ℤ) - 1) * (2 * (n : ℤ) + 1) :=
      mul_pos ha hb
    have hh : (2 * (n : ℤ) - 1) * (2 * (n : ℤ) + 1) * (W N T (n + 1) + 1) ≤
        (2 * (n : ℤ) - 1) * (2 * (n : ℤ) + 1) * (W N T n + 1) := by
      nlinarith only [hchain]
    have := Int.le_of_mul_le_mul_left hh hprod
    omega
  · rw [W_zero T (by omega)]
    exact W_nonneg T hn

/-- The counts are ordered at any two indices in the cap range or tail. -/
private theorem W_antitone {N i j : ℕ} (T : ℕ → Bool) (hi : 2 ≤ i) (hij : i ≤ j) :
    W N T j ≤ W N T i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (W_nonincreasing T (hi.trans hij)).trans ih

/-- The inverse finite difference is exactly the prescribed difference. -/
private theorem prescribedIncrement {N n : ℕ} (T : ℕ → Bool) (hn : 2 ≤ n) (hnN : n ≤ N) :
    2 * (n : ℤ) + 1 + (2 * (n : ℤ) - 1) * W N T n - slope N = delta N T n := by
  have h := W_exact T hn hnN
  unfold slope
  linarith

/-- The interval budget d is at least two, including N = 2. -/
theorem depthTwoBudget {N : ℕ} (T : ℕ → Bool) (hN : 2 ≤ N) :
    2 ≤ slope N - 2 * (W N T 2 + 3) := by
  have hM := commonMultiple_ge_three hN
  have hmiss := (missing_bounds T 2).1
  have hdelta : delta N T 2 ≤ 0 := by
    simp [delta, target, missing]
    split <;> omega
  have he := W_exact T (n := 2) (by omega) hN
  norm_num at he
  unfold slope
  have hprod : 0 ≤ ((N : ℤ) - 2) * commonMultiple N :=
    mul_nonneg (by omega) (by omega)
  nlinarith

/-- A lower bound on the penalty slope gives strict decay after cap saturation. -/
private theorem slope_gt_tail {N : ℕ} (hN : 2 ≤ N) :
    4 * (N : ℤ) - 1 < slope N := by
  have hM := commonMultiple_ge_three hN
  unfold slope
  have hprod : 0 ≤ (N : ℤ) * (commonMultiple N - 3) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

/-- The multiplicity of the cap j. The relevant indices are 2 through N. -/
private def capCount (N : ℕ) (T : ℕ → Bool) (j : ℕ) : ℤ :=
  W N T j - W N T (j + 1)

/-- The cumulative number of caps at least n, including the empty sum
at n = N+1. -/
private theorem capCount_sum {N n : ℕ} (T : ℕ → Bool) (hnN : n ≤ N + 1) :
    ∑ j ∈ Ico n (N + 1), capCount N T j = W N T n := by
  unfold capCount
  rw [sum_Ico_eq_sub _ hnN, sum_range_sub', sum_range_sub', W_zero T (n := N + 1) (by omega)]
  ring

/-- The truncated low square and the high squares weighted by their cap
multiplicities. -/
def H (N : ℕ) (T : ℕ → Bool) (n : ℕ) : ℤ :=
  ((min n (2 * N - 1) : ℕ) + 1 : ℤ) ^ 2 +
    ∑ j ∈ Ico 2 (N + 1), capCount N T j * ((min n j : ℕ) : ℤ) ^ 2

/-- The signed excess associated with this abstract square profile. -/
def beta (N : ℕ) (T : ℕ → Bool) (n : ℕ) : ℤ :=
  H N T n - (3 + W N T 2) - slope N * ((n : ℤ) - 1)

private theorem H_one {N : ℕ} (T : ℕ → Bool) (hN : 2 ≤ N) :
    H N T 1 = 4 + W N T 2 := by
  unfold H
  have hsum : (∑ j ∈ Ico 2 (N + 1), capCount N T j * ((min 1 j : ℕ) : ℤ) ^ 2) =
      ∑ j ∈ Ico 2 (N + 1), capCount N T j := by
    apply sum_congr rfl
    intro j hj
    have hj' := (mem_Ico.mp hj).1
    simp [min_eq_left (show 1 ≤ j by omega)]
  rw [hsum, capCount_sum T (by omega), min_eq_left (show 1 ≤ 2 * N - 1 by omega)]
  norm_num

private theorem beta_one {N : ℕ} (T : ℕ → Bool) (hN : 2 ≤ N) :
    beta N T 1 = 1 := by
  unfold beta
  rw [H_one T hN]
  norm_num

private theorem capSquare_step (n j : ℕ) :
    ((min (n + 1) j : ℕ) : ℤ) ^ 2 - ((min n j : ℕ) : ℤ) ^ 2 =
      if n + 1 ≤ j then 2 * (n : ℤ) + 1 else 0 := by
  by_cases h : n + 1 ≤ j
  · simp [h, min_eq_left (show n ≤ j by omega)]
    ring
  · simp [h, min_eq_right (show j ≤ n by omega), min_eq_right (show j ≤ n + 1 by omega)]

/-- Each active high cap adds 2n+1 from n to n+1. -/
private theorem H_step {N n : ℕ} (T : ℕ → Bool) (hn : 1 ≤ n) (hnN : n + 1 ≤ N) :
    H N T (n + 1) - H N T n =
      2 * ((n : ℤ) + 1) + 1 + (2 * (n : ℤ) + 1) * W N T (n + 1) := by
  have hsum :
      (∑ j ∈ Ico 2 (N + 1), capCount N T j * ((min (n + 1) j : ℕ) : ℤ) ^ 2) -
      (∑ j ∈ Ico 2 (N + 1), capCount N T j * ((min n j : ℕ) : ℤ) ^ 2) =
        (2 * (n : ℤ) + 1) * W N T (n + 1) := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub, capSquare_step]
    rw [← capCount_sum T (show n + 1 ≤ N + 1 by omega),
      mul_sum]
    calc
      _ = ∑ j ∈ Ico (n + 1) (N + 1),
          capCount N T j * (if n + 1 ≤ j then 2 * (n : ℤ) + 1 else 0) := by
        symm
        apply sum_subset (Ico_subset_Ico (by omega) le_rfl)
        intro j hj hj'
        have hbound := mem_Ico.mp hj
        have hnot : ¬ n + 1 ≤ j := by
          intro h
          exact hj' (mem_Ico.mpr ⟨h, hbound.2⟩)
        simp [hnot]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        simp [(mem_Ico.mp hj).1, mul_comm]
  unfold H
  rw [min_eq_left (show n + 1 ≤ 2 * N - 1 by omega),
    min_eq_left (show n ≤ 2 * N - 1 by omega)]
  push_cast
  push_cast at hsum
  linarith [show ((n : ℤ) + 1 + 1) ^ 2 - ((n : ℤ) + 1) ^ 2 =
    2 * ((n : ℤ) + 1) + 1 by ring]

private theorem beta_step {N n : ℕ} (T : ℕ → Bool) (hn : 1 ≤ n) (hnN : n + 1 ≤ N) :
    beta N T (n + 1) - beta N T n = delta N T (n + 1) := by
  have h := H_step T hn hnN
  have h' := prescribedIncrement T (show 2 ≤ n + 1 by omega) hnN
  push_cast at h'
  unfold beta
  push_cast
  linarith

private theorem beta_eq_target {N n : ℕ} (T : ℕ → Bool) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hN : 2 ≤ N) : beta N T n = target N T n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simpa [target, missing] using beta_one T hN
    · have hn' : 1 ≤ n := by omega
      have hstep := beta_step T hn' hnN
      have hp := ih hn' (by omega)
      simp [delta] at hstep
      linarith

/-- Beyond N the high squares are saturated and the low square grows by
at most 4N-1 per step. -/
private theorem H_tail_bound {N n : ℕ} (T : ℕ → Bool) (hN : 2 ≤ N) (hn : N ≤ n) :
    H N T (n + 1) - H N T n ≤ 4 * (N : ℤ) - 1 := by
  have hsum :
      (∑ j ∈ Ico 2 (N + 1), capCount N T j * ((min (n + 1) j : ℕ) : ℤ) ^ 2) =
      (∑ j ∈ Ico 2 (N + 1), capCount N T j * ((min n j : ℕ) : ℤ) ^ 2) := by
    apply sum_congr rfl
    intro j hj
    have hj' := (mem_Ico.mp hj).2
    rw [min_eq_right (show j ≤ n + 1 by omega), min_eq_right (show j ≤ n by omega)]
  unfold H
  rw [hsum]
  by_cases h : n < 2 * N - 1
  · rw [min_eq_left (show n + 1 ≤ 2 * N - 1 by omega),
      min_eq_left (show n ≤ 2 * N - 1 by omega)]
    push_cast
    have hn' : (n : ℤ) + 1 ≤ 2 * (N : ℤ) - 1 := by omega
    nlinarith
  · rw [min_eq_right (show 2 * N - 1 ≤ n + 1 by omega),
      min_eq_right (show 2 * N - 1 ≤ n by omega)]
    omega

private theorem decliningTail {N n : ℕ} (T : ℕ → Bool) (hN : 2 ≤ N) (hn : N ≤ n) :
    beta N T (n + 1) ≤ beta N T n - 1 := by
  have h := H_tail_bound T hN hn
  have hs := slope_gt_tail hN
  unfold beta
  push_cast
  linarith

private theorem beta_tail_bound {N n : ℕ} (T : ℕ → Bool) (hN : 2 ≤ N) (hn : N ≤ n) :
    beta N T n ≤ 1 - ((n : ℤ) - (N : ℤ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [beta_eq_target T (by omega) le_rfl hN]
    have hm := commonMultiple_ge_three hN
    have hmiss := (missing_bounds T N).1
    unfold target
    nlinarith
  | succ n hn ih =>
    have h := decliningTail T hN hn
    push_cast
    linarith

theorem beta_tail_nonpos {N n : ℕ} (T : ℕ → Bool) (hN : 2 ≤ N) (hn : N < n) :
    beta N T n ≤ 0 := by
  have := beta_tail_bound T hN hn.le
  omega

/-- Positive support at all indices at least two, with arbitrary indicator
values on the prescribed finite interval. -/
private theorem beta_pos_iff {N n : ℕ} (T : ℕ → Bool) (hN : 2 ≤ N) (hn : 2 ≤ n) :
    0 < beta N T n ↔ n ≤ N ∧ T n = true := by
  by_cases h : n ≤ N
  · rw [beta_eq_target T (by omega) h hN]
    have hm := commonMultiple_ge_three hN
    unfold target missing
    simp [show n ≠ 1 by omega, h]
    cases T n <;> simp
    omega
  · have := beta_tail_nonpos T hN (by omega : N < n)
    simp [h, not_lt.mpr this]

/-- For any bounded finite target, the abstract profile realizes exactly T.
This includes the empty target and permits N = 2. -/
theorem finite_target {N : ℕ} (T : Finset ℕ) (hN : 2 ≤ N)
    (hT : ∀ n ∈ T, 2 ≤ n ∧ n ≤ N) :
    ∀ n : ℕ, (2 ≤ n ∧ 0 < beta N (fun j => decide (j ∈ T)) n) ↔ n ∈ T := by
  intro n
  constructor
  · rintro ⟨hn, hp⟩
    have hh := (beta_pos_iff (fun j => decide (j ∈ T)) hN hn).mp hp
    simpa using hh.2
  · intro ht
    obtain ⟨hn, hnN⟩ := hT n ht
    exact ⟨hn, (beta_pos_iff (fun j => decide (j ∈ T)) hN hn).mpr ⟨hnN, by simp [ht]⟩⟩

/-- The height of column h is the greatest occupied level in the profile.
The ambient Fin type has exactly w 2 columns. -/
private def capOfCounts (N : ℕ) (w : ℕ → ℕ) (h : Fin (w 2)) : ℕ :=
  ((Icc 2 N).filter fun j => h.val < w j).sup id

private theorem capOfCounts_le (N : ℕ) (w : ℕ → ℕ) (h : Fin (w 2)) :
    capOfCounts N w h ≤ N := by
  apply Finset.sup_le
  intro j hj
  exact (mem_Icc.mp (mem_filter.mp hj).1).2

/-- The occupied columns of a level are precisely its initial segment. -/
private theorem le_capOfCounts_iff {N : ℕ} {w : ℕ → ℕ}
    (hw : ∀ i j, 2 ≤ i → i ≤ j → w j ≤ w i)
    (hz : ∀ j, N < j → w j = 0)
    (h : Fin (w 2)) {n : ℕ} (hn : 2 ≤ n) :
    n ≤ capOfCounts N w h ↔ h.val < w n := by
  unfold capOfCounts
  rw [Finset.le_sup_iff (show (⊥ : ℕ) < n by change 0 < n; omega)]
  constructor
  · rintro ⟨j, hj, hnj⟩
    exact lt_of_lt_of_le (mem_filter.mp hj).2 (hw n j hn hnj)
  · intro hlt
    have hnN : n ≤ N := by
      by_contra! hN
      rw [hz n hN] at hlt
      omega
    exact ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, hnN⟩, hlt⟩, le_rfl⟩

private theorem capOfCounts_bounds {N : ℕ} {w : ℕ → ℕ}
    (hw : ∀ i j, 2 ≤ i → i ≤ j → w j ≤ w i)
    (hz : ∀ j, N < j → w j = 0) (h : Fin (w 2)) :
    2 ≤ capOfCounts N w h ∧ capOfCounts N w h ≤ N :=
  ⟨(le_capOfCounts_iff hw hz h le_rfl).mpr h.isLt, capOfCounts_le N w h⟩

/-- All thresholds, including 0 and 1 and the zero tail. -/
private theorem card_threshold {N : ℕ} {w : ℕ → ℕ}
    (hw : ∀ i j, 2 ≤ i → i ≤ j → w j ≤ w i)
    (hz : ∀ j, N < j → w j = 0) (n : ℕ) :
    (univ.filter fun h : Fin (w 2) => n ≤ capOfCounts N w h).card =
      w (max 2 n) := by
  have heq : (univ.filter fun h : Fin (w 2) => n ≤ capOfCounts N w h) =
      univ.filter fun h : Fin (w 2) => h.val < w (max 2 n) := by
    ext h
    simp only [mem_filter, mem_univ, true_and]
    rw [← le_capOfCounts_iff hw hz h (le_max_left 2 n), max_le_iff]
    simp [(capOfCounts_bounds hw hz h).1]
  rw [heq, Fin.card_filter_val_lt, min_eq_right (hw 2 (max 2 n) le_rfl (le_max_left 2 n))]

/-- The number of columns with height exactly j is the difference of adjacent
threshold counts. -/
private theorem card_exact {N : ℕ} {w : ℕ → ℕ}
    (hw : ∀ i j, 2 ≤ i → i ≤ j → w j ≤ w i)
    (hz : ∀ j, N < j → w j = 0) {j : ℕ} (hj : 2 ≤ j) :
    (univ.filter fun h : Fin (w 2) => capOfCounts N w h = j).card =
      w j - w (j + 1) := by
  let s := univ.filter fun h : Fin (w 2) => j ≤ capOfCounts N w h
  let t := univ.filter fun h : Fin (w 2) => j + 1 ≤ capOfCounts N w h
  have hsub : t ⊆ s := by
    intro h ht
    have ht' := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have heq : (univ.filter fun h : Fin (w 2) => capOfCounts N w h = j) = s \ t := by
    ext h
    simp [s, t]
    omega
  rw [heq, card_sdiff_of_subset hsub]
  dsimp only [s, t]
  rw [card_threshold hw hz j, card_threshold hw hz (j + 1),
    max_eq_right hj, max_eq_right (show 2 ≤ j + 1 by omega)]

/-- The natural profile attached to the explicit integer W. -/
private def widths (N : ℕ) (T : ℕ → Bool) (n : ℕ) : ℕ := (W N T n).toNat

private theorem widths_antitone (N : ℕ) (T : ℕ → Bool) :
    ∀ i j, 2 ≤ i → i ≤ j → widths N T j ≤ widths N T i :=
  fun _ _ hi hij => Int.toNat_le_toNat (W_antitone T hi hij)

private theorem widths_tail (N : ℕ) (T : ℕ → Bool) :
    ∀ j, N < j → widths N T j = 0 := by
  intro j hj
  simp [widths, W_zero T hj]

/-- Actual cap heights indexed by Fin of the explicit W_2. -/
def cap (N : ℕ) (T : ℕ → Bool) : Fin ((W N T 2).toNat) → ℕ :=
  capOfCounts N (widths N T)

theorem cap_bounds (N : ℕ) (T : ℕ → Bool) (h : Fin ((W N T 2).toNat)) :
    2 ≤ cap N T h ∧ cap N T h ≤ N :=
  capOfCounts_bounds (widths_antitone N T) (widths_tail N T) h

private theorem cap_multiplicity (N : ℕ) (T : ℕ → Bool) {j : ℕ} (hj : 2 ≤ j) :
    ((univ.filter fun h => cap N T h = j).card : ℤ) = capCount N T j := by
  change ((univ.filter fun h => capOfCounts N (widths N T) h = j).card : ℤ) = _
  rw [card_exact (widths_antitone N T) (widths_tail N T) hj,
    Int.natCast_sub (widths_antitone N T j (j + 1) hj (by omega))]
  unfold widths capCount
  rw [Int.toNat_of_nonneg (W_nonneg T hj),
    Int.toNat_of_nonneg (W_nonneg T (show 2 ≤ j + 1 by omega))]

/-- Grouping the actual caps by height gives the original weighted high-square
sum at every index. -/
private theorem cap_square_sum (N : ℕ) (T : ℕ → Bool) (n : ℕ) :
    (∑ h, ((min n (cap N T h) : ℕ) : ℤ)^2) =
      ∑ j ∈ Ico 2 (N + 1), capCount N T j * ((min n j : ℕ) : ℤ)^2 := by
  have hmap : ∀ h ∈ (univ : Finset (Fin ((W N T 2).toNat))),
      cap N T h ∈ Ico 2 (N + 1) := by
    intro h _
    have hb := cap_bounds N T h
    exact mem_Ico.mpr ⟨hb.1, by omega⟩
  rw [← sum_fiberwise_of_maps_to hmap (fun h => ((min n (cap N T h) : ℕ) : ℤ)^2)]
  apply sum_congr rfl
  intro j hj
  calc
    _ = ∑ h ∈ univ with cap N T h = j, ((min n j : ℕ) : ℤ)^2 := by
      apply sum_congr rfl
      intro h hh
      rw [(mem_filter.mp hh).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, cap_multiplicity N T (mem_Ico.mp hj).1]

/-- The actual cap family realizes the full square profile H, including n=0. -/
private theorem cap_profile (N : ℕ) (T : ℕ → Bool) (n : ℕ) :
    (((min n (2 * N - 1) + 1)^2 +
      ∑ h, (min n (cap N T h))^2 : ℕ) : ℤ) = H N T n := by
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_sum, Nat.cast_one]
  rw [cap_square_sum]
  rfl

/-- Exact truncated fringe cardinality with the cap family from W. -/
theorem fringe_profile {N a : ℕ} (T : ℕ → Bool) (hN : 2 ≤ N)
    (ha : ((W N T 2).toNat + 1) * (2 * (2 * N - 1) + 1) ≤ a) (n : ℕ) :
    (((n • Fringe.fringe a (2 * N - 1)
        (2 * (2 * N - 1) + 1) (cap N T)).filter
        (fun x => x < (2 * N - 1 + 1) * a)).card : ℤ) = H N T n := by
  rw [Fringe.card_truncated_fringe (cap N T) ha
    (fun h => by have := (cap_bounds N T h).2; omega)
    (fun h => (cap_bounds N T h).1) n]
  exact cap_profile N T n

end D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
