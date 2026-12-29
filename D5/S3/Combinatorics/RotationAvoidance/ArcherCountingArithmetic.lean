/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic
   mirror-E: none(waiver:run-count-identities)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Sum]
   utility: none
   digest: Finite run sums and inclusion-exclusion identities simplify the two cutoff counts. -/

import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators

namespace ArcherCountingArithmetic

private theorem square_div_mod_four (m : ℕ) :
    m ^ 2 / 4 = (m / 2) ^ 2 + (m / 2) * (m % 2) ∧ m ^ 2 % 4 = m % 2 := by
  obtain ⟨a, ha | ha⟩ : ∃ a : ℕ, m = 2 * a ∨ m = 2 * a + 1 := ⟨m / 2, by omega⟩
  · rw [ha, show (2 * a) ^ 2 = 4 * a ^ 2 by ring,
      show (2 * a) / 2 = a by omega, show (2 * a) % 2 = 0 by omega,
      Nat.mul_zero, Nat.add_zero]
    constructor <;> omega
  · rw [ha, show (2 * a + 1) ^ 2 = 4 * (a ^ 2 + a) + 1 by ring,
      show (2 * a + 1) / 2 = a by omega, show (2 * a + 1) % 2 = 1 by omega,
      Nat.mul_one]
    constructor <;> omega

/-- A square has remainder zero or one modulo four, so doubling its quarter
quotient gives its half quotient. -/
theorem two_mul_square_div_four (m : ℕ) : 2 * (m ^ 2 / 4) = m ^ 2 / 2 := by
  have hmod := (square_div_mod_four m).2
  omega

private theorem sum_run_choices (m : ℕ) :
    (∑ i ∈ Finset.range (m / 2), (m - (2 * i + 1))) = m ^ 2 / 4 := by
  let a := m / 2
  let r := m % 2
  have hm : m = 2 * a + r := by
    dsimp [a, r]
    omega
  have hreflect : (∑ i ∈ Finset.range a, (m - (2 * i + 1))) =
      ∑ i ∈ Finset.range a, (2 * i + 1 + r) := by
    rw [← Finset.sum_range_reflect (fun i => 2 * i + 1 + r) a]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  have htri : a * (a - 1) + a = a ^ 2 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, pow_two]
    exact Nat.sub_add_cancel (Nat.le_mul_self a)
  calc
    _ = ∑ i ∈ Finset.range a, (2 * i + 1 + r) := hreflect
    _ = (∑ i ∈ Finset.range a, i) * 2 + a + a * r := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hsum : (∑ i ∈ Finset.range a, 2 * i) = (∑ i ∈ Finset.range a, i) * 2 := by
        calc
          _ = ∑ i ∈ Finset.range a, i * 2 :=
            Finset.sum_congr rfl (fun i _ => Nat.mul_comm 2 i)
          _ = _ := (Finset.sum_mul (Finset.range a) (fun i => i) 2).symm
      rw [hsum]
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, Nat.mul_one]
    _ = a ^ 2 + a * r := by rw [Finset.sum_range_id_mul_two, htri]
    _ = _ := (square_div_mod_four m).1.symm

/-- The nonidentity run count for each of the two classes at length at most two.
The run parameter in the count is `i + 1`. -/
theorem sum_runs_length_at_most_two (n : ℕ) :
    (∑ i ∈ Finset.range ((n - 1) / 2), (n - 2 * (i + 1))) = (n - 1) ^ 2 / 4 := by
  rw [← sum_run_choices (n - 1)]
  apply Finset.sum_congr rfl
  intro i _
  omega

/-- The run count of the strings excluded from length four in each class.
The run parameter in the count is `i + 1`. -/
theorem sum_runs_length_four_exceptions (n : ℕ) :
    (∑ i ∈ Finset.range (n / 2), (n - 2 * (i + 1) + 1)) = n ^ 2 / 4 := by
  rw [← sum_run_choices n]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  omega

/-- Inclusion-exclusion for decreasing length at most two. -/
theorem length_at_most_two (n : ℕ) (hn : 2 ≤ n) :
    1 + 2 * ((n - 1) ^ 2 / 4) - (n - 2) = 1 + ((n - 2) ^ 2 + 1) / 2 := by
  have hstep : n - 1 = (n - 2) + 1 := by omega
  have hsquare : (n - 1) ^ 2 = (n - 2) ^ 2 + 2 * (n - 2) + 1 := by
    rw [hstep]
    ring
  rw [two_mul_square_div_four, hsquare]
  omega

/-- The denominator identity after using Pascal's rule in the `k = 4` count. -/
theorem length_four_denominator (n : ℕ) (hn : 3 ≤ n) :
    2 * (n ^ 2 / 4) + (3 * (n - 2) + 1) / 2 + 1 =
      2 * n + (n - 1).choose 2 + (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  rw [two_mul_square_div_four, show m + 3 - 1 = m + 2 by omega,
    show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
  have hchoose : (m + 2).choose 2 * 2 = (m + 2) * (m + 1) := by
    have h := Nat.choose_succ_right_eq (m + 2) 1
    rw [Nat.choose_one_right, show m + 2 - 1 = m + 1 by omega] at h
    exact h
  have hsquare : (m + 3) ^ 2 = (m + 2) * (m + 1) + 3 * m + 7 := by ring
  rw [hsquare, ← hchoose]
  omega

private theorem first_four_choose_le_pow (m : ℕ) (hm : 2 ≤ m) :
    1 + m + m.choose 2 + m.choose 3 ≤ 2 ^ m := by
  by_cases h : m = 2
  · subst m
    decide
  have hsub : Finset.range 4 ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
  calc
    _ = (∑ i ∈ Finset.range 4, m.choose i) := by
      rw [Finset.sum_range_succ (fun i => m.choose i) 3,
        Finset.sum_range_succ (fun i => m.choose i) 2,
        Finset.sum_range_succ (fun i => m.choose i) 1,
        Finset.sum_range_succ (fun i => m.choose i) 0]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right]
    _ ≤ (∑ i ∈ Finset.range (m + 1), m.choose i) := Finset.sum_le_sum_of_subset hsub
    _ = _ := Nat.sum_range_choose m

private theorem le_choose_three_add_two (m : ℕ) : m ≤ (m + 2).choose 3 := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hstep := Nat.choose_succ_right (m.succ + 2) 2 (by omega)
    rw [show m.succ + 2 - 1 = m + 2 by omega] at hstep
    change (m + 1 + 2).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 at hstep
    have hpos : 0 < (m + 2).choose 2 := Nat.choose_pos (by omega)
    omega

/-- Adding back the excluded terms in the length-four count, with all
subtractions justified in `ℕ`. -/
theorem length_four_add_back (n : ℕ) (hn : 3 ≤ n) :
    (2 * (2 ^ (n - 2) - n ^ 2 / 4) - ((n - 1).choose 3 - (n - 3))) +
        (2 * (n ^ 2 / 4) + (n - 1).choose 3) = 2 ^ (n - 1) + (n - 3) := by
  have hrow := first_four_choose_le_pow (n - 1) (by omega)
  have hden := length_four_denominator n hn
  have hpow : (2 : ℕ) ^ (n - 1) = 2 ^ (n - 2) * 2 := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.pow_succ]
  have hintersection : n - 3 ≤ (n - 1).choose 3 := by
    simpa only [show n - 3 + 2 = n - 1 by omega] using le_choose_three_add_two (n - 3)
  -- The first four binomial coefficients bound the quarter-square and intersection terms.
  have hbudget : 2 * (n ^ 2 / 4) + (n - 1).choose 3 ≤ 2 ^ (n - 1) + (n - 3) := by
    omega
  have hquarter : n ^ 2 / 4 ≤ 2 ^ (n - 2) := by omega
  have hfour : (n - 1).choose 3 - (n - 3) ≤ 2 * (2 ^ (n - 2) - n ^ 2 / 4) := by omega
  omega

/-- Subtract the exact length-four count from the unrestricted count to
obtain the count for the `k = 4` cutoff. All subtractions are in `ℕ`. -/
theorem k_four (n : ℕ) (hn : 3 ≤ n) :
    (2 ^ n + 1 - (2 * n + n.choose 3)) -
        (2 * (2 ^ (n - 2) - n ^ 2 / 4) - ((n - 1).choose 3 - (n - 3))) =
      2 ^ (n - 1) - (3 * (n - 2) + 1) / 2 := by
  have hden := length_four_denominator n hn
  have hfour := length_four_add_back n hn
  have hpascal : n.choose 3 = (n - 1).choose 2 + (n - 1).choose 3 :=
    Nat.choose_succ_right n 2 (by omega)
  have hpow : (2 : ℕ) ^ n = 2 ^ (n - 1) * 2 := by
    calc
      _ = (2 : ℕ) ^ ((n - 1) + 1) := congrArg (fun i : ℕ => (2 : ℕ) ^ i) (by omega)
      _ = _ := Nat.pow_succ 2 (n - 1)
  have hchoose : n - 2 ≤ (n - 1).choose 2 := by
    have h := Nat.choose_succ_right (n - 1) 1 (by omega)
    change (n - 1).choose 2 = (n - 1 - 1).choose 1 + (n - 1 - 1).choose 2 at h
    rw [Nat.choose_one_right, show n - 1 - 1 = n - 2 by omega] at h
    omega
  have hrow := first_four_choose_le_pow (n - 1) (by omega)
  have hpenalty : (3 * (n - 2) + 1) / 2 ≤ 2 ^ (n - 1) := by omega
  have hunrestricted : 2 * n + n.choose 3 ≤ 2 ^ n + 1 := by omega
  clear hrow hchoose
  omega

end ArcherCountingArithmetic
