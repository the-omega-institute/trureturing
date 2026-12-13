/- GID: D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The shifted Fibonacci count exceeds smaller-base exponentials at an odd order. -/

import Mathlib.NumberTheory.Real.GoldenRatio

namespace EqualIndegreeParity.FibGrowth

open scoped goldenRatio

/-- A positive multiple of the larger exponential eventually dominates any fixed
multiple of the smaller exponential. -/
private theorem exists_forall_ge_mul_pow_lt_mul_pow {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {a b : K} (hb : 0 < b) (hba : b < a)
    (C : K) {c : K} (hc : 0 < c) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → C * b ^ n < c * a ^ n := by
  have hratio : 1 < a / b := (one_lt_div hb).2 hba
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (C / c) hratio
  refine ⟨M, fun n hn => ?_⟩
  have h := hM.trans_le (pow_le_pow_right₀ hratio.le hn)
  rw [div_pow, lt_div_iff₀ (pow_pos hb n), div_mul_eq_mul_div₀, div_lt_iff₀ hc] at h
  simpa only [mul_comm (a ^ n) c] using h

/-- The Fibonacci sequence dominates golden-ratio powers with an index shift of two. -/
private theorem goldenRatio_pow_le_fib_add_two (n : ℕ) : φ ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have hf : (Nat.fib (n + 1) : ℝ) ≤ (Nat.fib (n + 2) : ℝ) := by
    exact_mod_cast Nat.fib_mono (Nat.le_succ (n + 1))
  apply le_of_mul_le_mul_left ?_ (pow_pos Real.goldenRatio_pos 2)
  calc
    φ ^ 2 * φ ^ n = φ ^ (n + 2) := by rw [← pow_add, add_comm 2 n]
    _ = φ * Nat.fib (n + 2) + Nat.fib (n + 1) :=
      (Real.goldenRatio_mul_fib_succ_add_fib (n + 1)).symm
    _ ≤ φ ^ 2 * Nat.fib (n + 2) := by
      rw [Real.goldenRatio_sq, add_mul, one_mul]
      exact add_le_add (le_refl _) hf

/-- The shifted Fibonacci sequence eventually exceeds any fixed multiple of the
powers of a positive base below the golden ratio. -/
private theorem eventually_mul_pow_lt_fib_sub_one {b : ℝ} (hb : 0 < b) (hba : b < φ) (C : ℝ) :
    ∃ M : ℕ, 3 ≤ M ∧ ∀ N : ℕ, M ≤ N → C * b ^ N < (Nat.fib (N - 1) : ℝ) := by
  have hφ : 0 < φ ^ 3 := pow_pos Real.goldenRatio_pos 3
  obtain ⟨M, hM⟩ := exists_forall_ge_mul_pow_lt_mul_pow hb hba C (inv_pos.mpr hφ)
  refine ⟨max M 3, le_max_right _ _, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := (le_max_right M 3).trans hN
  calc
    C * b ^ N < (φ ^ 3)⁻¹ * φ ^ N := hM N ((le_max_left M 3).trans hN)
    _ = φ ^ (N - 3) := by
      rw [inv_mul_eq_div, div_eq_iff hφ.ne', ← pow_add, Nat.sub_add_cancel hN3]
    _ ≤ (Nat.fib (N - 1) : ℝ) := by
      simpa only [show N - 3 + 2 = N - 1 by omega] using goldenRatio_pow_le_fib_add_two (N - 3)

/-- There is an odd order at least three where the shifted Fibonacci number
exceeds the proposed exponential bound. -/
theorem exists_odd_mul_pow_lt_fib_sub_one {b : ℝ} (hb : 0 < b) (hba : b < φ) (C : ℝ) :
    ∃ N : ℕ, 3 ≤ N ∧ Odd N ∧ C * b ^ N < (Nat.fib (N - 1) : ℝ) := by
  obtain ⟨M, hM3, hM⟩ := eventually_mul_pow_lt_fib_sub_one hb hba C
  exact ⟨2 * M + 1, by omega, ⟨M, rfl⟩, hM _ (by omega)⟩

end EqualIndegreeParity.FibGrowth
