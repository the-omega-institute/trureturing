/- GID: D5/S1/Recurrence/Asymptotic/HannaA092687
   generality: I
   mirror-B: D5/B/S1/Recurrence/Asymptotic/HannaA092687
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The real nth roots of OEIS A092687 converge to three. -/

import OmegaBuild.Commands
import D5.S3.Analytic.Polynomial.A192205RootLimit

/-! # Root limit of OEIS A092687

Hanna's binomial recurrence gives the common endpoints of the rows of A092686.
Its transform on powers of three satisfies a two-step recurrence. The resulting
bounds on that transform control both sides of the original recurrence.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S1.Recurrence.Asymptotic.HannaA092687

open Filter Finset
open scoped BigOperators Topology

/-- OEIS A092687, starting at index zero, in Hanna's recurrence. -/
def sequence : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      ∑ k ∈ range ((n + 1) / 2 + 1),
        if _ : k ≤ (n + 1) / 2 then
          (n + 1 - k).choose k * 2 ^ (n + 1 - 2 * k) * sequence k
        else 0
termination_by n => n
decreasing_by omega

private def weight (n k : ℕ) : ℕ :=
  (n - k).choose k * 2 ^ (n - 2 * k)

private theorem recurrence {n : ℕ} (hn : 0 < n) :
    sequence n = ∑ k ∈ range (n / 2 + 1), weight n k * sequence k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [sequence]
  exact sum_congr rfl fun k hk => by
    simp [weight, show k ≤ (m + 1) / 2 by simpa using mem_range.mp hk]

private theorem weight_zero {n k : ℕ} (h : n < 2 * k) : weight n k = 0 := by
  simp [weight, Nat.choose_eq_zero_of_lt (show n - k < k by omega)]

private theorem weight_step (n k : ℕ) :
    weight (n + 2) (k + 1) = 2 * weight (n + 1) (k + 1) + weight n k := by
  rcases lt_trichotomy n (2 * k) with h | h | h
  · rw [weight_zero (by omega : n + 2 < 2 * (k + 1)),
        weight_zero (by omega : n + 1 < 2 * (k + 1)), weight_zero h]
  · rw [weight_zero (by omega : n + 1 < 2 * (k + 1))]
    simp [weight, show n + 2 - (k + 1) = k + 1 by omega,
      show n + 2 - 2 * (k + 1) = 0 by omega,
      show n - k = k by omega, show n - 2 * k = 0 by omega]
  · unfold weight
    rw [show n + 2 - (k + 1) = (n - k) + 1 by omega, Nat.choose_succ_succ',
      show n + 1 - (k + 1) = n - k by omega,
      show n + 2 - 2 * (k + 1) = n - 2 * k by omega,
      show n - 2 * k = (n + 1 - 2 * (k + 1)) + 1 by omega, pow_succ]
    ring

private def weighted (n : ℕ) : ℕ :=
  ∑ k ∈ range (n / 2 + 1), weight n k * 3 ^ k

private theorem weighted_eq_sum {n m : ℕ} (hm : n / 2 + 1 ≤ m) :
    weighted n = ∑ k ∈ range m, weight n k * 3 ^ k := by
  apply sum_subset (range_mono hm)
  intro k _ hk
  have hk' : n < 2 * k := by
    simp only [mem_range] at hk
    omega
  simp [weight_zero hk']

private theorem weighted_step (n : ℕ) :
    weighted (n + 2) = 2 * weighted (n + 1) + 3 * weighted n := by
  have split (m : ℕ) :
      (∑ k ∈ range (m + 1), weight (m + 1) k * 3 ^ k) =
        (∑ k ∈ range m, weight (m + 1) (k + 1) * 3 ^ (k + 1)) + 2 ^ (m + 1) := by
    rw [sum_range_succ']
    simp [weight]
  rw [weighted_eq_sum (n := n + 2) (m := n + 2) (by omega), split (n + 1),
    weighted_eq_sum (n := n + 1) (m := n + 1) (by omega), split n]
  rw [show (∑ k ∈ range n, weight (n + 1) (k + 1) * 3 ^ (k + 1)) =
      ∑ k ∈ range (n + 1), weight (n + 1) (k + 1) * 3 ^ (k + 1) by
        rw [sum_range_succ, weight_zero (by omega : n + 1 < 2 * (n + 1))]
        simp]
  rw [weighted_eq_sum (n := n) (m := n + 1) (by omega)]
  simp_rw [weight_step, add_mul, sum_add_distrib]
  have firstPart :
      (∑ k ∈ range (n + 1), 2 * weight (n + 1) (k + 1) * 3 ^ (k + 1)) =
        2 * ∑ k ∈ range (n + 1), weight (n + 1) (k + 1) * 3 ^ (k + 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => mul_assoc _ _ _
  have secondPart :
      (∑ k ∈ range (n + 1), weight n k * 3 ^ (k + 1)) =
        3 * ∑ k ∈ range (n + 1), weight n k * 3 ^ k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [pow_succ]; ring
  rw [firstPart, secondPart, pow_succ (2 : ℕ) (n + 1)]
  ring

private theorem weighted_bounds (n : ℕ) :
    2 * 3 ^ n ≤ 3 * weighted n ∧ weighted n ≤ 3 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [weighted, weight, sum_range_succ]
  | one => norm_num [weighted, weight, sum_range_succ]
  | more n h₀ h₁ =>
      rw [weighted_step, pow_succ (3 : ℕ) (n + 1), pow_succ (3 : ℕ) n]
      exact ⟨by omega, by omega⟩

private theorem sequence_bounds (n : ℕ) :
    3 ^ n ≤ (n + 1) * sequence n ∧ sequence n ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | n
      · norm_num [sequence]
      rcases n with _ | n
      · norm_num [recurrence (by decide : 0 < (1 : ℕ)), sum_range_succ, weight, sequence]
      have hupper : sequence (n + 2) ≤ weighted (n + 2) := by
        rw [recurrence (by omega), weighted]
        apply sum_le_sum
        intro k hk
        exact Nat.mul_le_mul_left _ (ih k (by have := mem_range.mp hk; omega)).2
      have hlower : 2 * weighted (n + 2) ≤ (n + 4) * sequence (n + 2) := by
        rw [weighted, recurrence (by omega), mul_sum, mul_sum]
        apply sum_le_sum
        intro k hk
        have hkn := mem_range.mp hk
        have h := (ih k (by omega)).1
        have hscaled : 2 * 3 ^ k ≤ (n + 4) * sequence k :=
          (Nat.mul_le_mul_left 2 h).trans (by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega))
        simpa only [mul_left_comm] using Nat.mul_le_mul_left (weight (n + 2) k) hscaled
      have hscaled := Nat.mul_le_mul_left 3 hlower
      have hcompare := Nat.mul_le_mul_right (sequence (n + 2))
        (show 3 * (n + 4) ≤ 4 * (n + 3) by omega)
      rw [← mul_assoc] at hscaled
      have hcompare' : 3 * ((n + 4) * sequence (n + 2)) ≤
          4 * ((n + 3) * sequence (n + 2)) := by
        simpa only [mul_assoc] using hcompare
      have hS := (weighted_bounds (n + 2)).1
      change 3 ^ (n + 2) ≤ (n + 3) * sequence (n + 2) ∧ sequence (n + 2) ≤ 3 ^ (n + 2)
      exact ⟨by omega, hupper.trans (weighted_bounds _).2⟩

/-- The full real root-limit conjecture for the zero-indexed OEIS A092687. -/
theorem result : Tendsto (fun n : ℕ => (sequence n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 3) := by
  have hdegree := D5.S3.Analytic.Polynomial.A192205RootLimit.degree_root_limit
  have hlower : Tendsto (fun n : ℕ => 3 / (3 * (n : ℝ) + 1) ^ (1 / (n : ℝ)))
      atTop (𝓝 3) := by
    simpa only [Pi.div_def, div_one] using
      (tendsto_const_nhds (x := (3 : ℝ))).div hdegree one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hroot : ((3 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 3 := by
      simpa [one_div] using Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 3 by norm_num)
        (show n ≠ 0 by omega)
    have hbound : (3 : ℝ) ^ n ≤ (3 * (n : ℝ) + 1) * (sequence n : ℝ) := by
      exact_mod_cast ((sequence_bounds n).1.trans
        (Nat.mul_le_mul_right (sequence n) (show n + 1 ≤ 3 * n + 1 by omega)))
    have hdiv : (3 : ℝ) ^ n / (3 * (n : ℝ) + 1) ≤ (sequence n : ℝ) :=
      (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hbound)
    have h := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [Real.div_rpow (by positivity) (by positivity), hroot] at h
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hbound : (sequence n : ℝ) ≤ (3 : ℝ) ^ n := by
      exact_mod_cast (sequence_bounds n).2
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hbound (by positivity : 0 ≤ 1 / (n : ℝ))
    simpa [one_div, Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 3 by norm_num)
      (show n ≠ 0 by omega)] using h

end D5.S1.Recurrence.Asymptotic.HannaA092687
