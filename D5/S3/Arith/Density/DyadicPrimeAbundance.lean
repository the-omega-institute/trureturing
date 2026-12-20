/- GID: D5/S3/Arith/Density/DyadicPrimeAbundance
   generality: G
   mirror-B: D5/B/S3/Arith/Density/DyadicPrimeAbundance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.NumberTheory.Chebyshev]
   utility: none
   digest: Arbitrarily large dyadic exponents have at least three times the exponent many primes in their dyadic interval. -/

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

open scoped BigOperators
open Filter

namespace D5.S3.Arith.Density.DyadicPrimeAbundance

/-- The primes in the half-open interval `(2^(j-1), 2^j]`. -/
def dyadicPrimes (j : ℕ) : Finset ℕ :=
  (2 ^ j : ℕ).primesLE \ (2 ^ (j - 1) : ℕ).primesLE

private theorem dyadicPrimes_step (j : ℕ) :
    (dyadicPrimes (j + 1)).card + Nat.primeCounting (2 ^ j) =
      Nat.primeCounting (2 ^ (j + 1)) := by
  have hsubset := Nat.primesLE_mono
    (show (2 : ℕ) ^ j ≤ 2 ^ (j + 1) from pow_le_pow_right₀ (by decide) (by omega))
  simpa only [dyadicPrimes, Nat.add_sub_cancel, Nat.primesLE_card_eq_primeCounting] using
    Finset.card_sdiff_add_card_eq_card hsubset

private theorem primeCounting_telescope (start length : ℕ) :
    Nat.primeCounting (2 ^ (start + length)) =
      Nat.primeCounting (2 ^ start) +
        ∑ i ∈ Finset.range length, (dyadicPrimes (start + i + 1)).card := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc (Nat.primeCounting (2 ^ start)), ← ih]
    exact (dyadicPrimes_step (start + length)).symm.trans (Nat.add_comm _ _)

private theorem primeCounting_quadratic_upper {start : ℕ}
    (hsmall : ∀ j ≥ start, (dyadicPrimes j).card ≤ 3 * j) {j : ℕ} (hj : start ≤ j) :
    Nat.primeCounting (2 ^ j) ≤ Nat.primeCounting (2 ^ start) + 3 * j ^ 2 := by
  let length := j - start
  have hj_eq : start + length = j := Nat.add_sub_of_le hj
  rw [← hj_eq, primeCounting_telescope, hj_eq]
  apply Nat.add_le_add_left
  calc
    (∑ i ∈ Finset.range length, (dyadicPrimes (start + i + 1)).card)
        ≤ ∑ _i ∈ Finset.range length, 3 * j := by
      apply Finset.sum_le_sum
      intro i hi
      have hi := Finset.mem_range.mp hi
      exact (hsmall _ (by omega)).trans (Nat.mul_le_mul_left 3 (by omega))
    _ = length * (3 * j) :=
      (Finset.sum_const_nat (fun _ _ => rfl)).trans (by rw [Finset.card_range])
    _ ≤ j * (3 * j) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 3 * j ^ 2 := by ring

private theorem primeCounting_dyadic_lower {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ j ≤ (j : ℝ) * (Nat.primeCounting (2 ^ j) : ℝ) + ((j : ℝ) + 1) := by
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log ((2 : ℝ) ^ j + 1) ≤ ((j : ℝ) + 1) * Real.log 2 := by
    rw [← Nat.cast_succ, ← Real.log_pow]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).2
    rw [pow_succ]
    linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
  have hbound := Chebyshev.pi_ge (2 ^ j)
  push_cast at hbound
  rw [Real.log_pow] at hbound
  have hmul := (div_le_iff₀ (mul_pos hjpos hlog)).mp hbound
  apply le_of_mul_le_mul_of_pos_right ?_ hlog
  nlinarith only [hmul, hlog_le]

private theorem eventually_dyadic_growth (baseline : ℕ) :
    ∀ᶠ j : ℕ in atTop, (j : ℝ) * ((baseline : ℝ) + 3 * (j : ℝ) ^ 2) + ((j : ℝ) + 1) <
      (2 : ℝ) ^ j := by
  let coefficient : ℝ := (baseline : ℝ) + 5
  have hcoefficient : 0 < coefficient := by dsimp [coefficient]; positivity
  have hlimit := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
  have hratio := (tendsto_order.1 hlimit).2 _ (inv_pos.mpr hcoefficient)
  filter_upwards [hratio, eventually_ge_atTop (1 : ℕ)] with j hratio hj
  have hj_one : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_cube : (j : ℝ) ≤ (j : ℝ) ^ 3 := le_self_pow₀ hj_one (by decide)
  have hlinear := mul_le_mul_of_nonneg_left hj_cube (Nat.cast_nonneg baseline : (0 : ℝ) ≤ baseline)
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have hfast : coefficient * (j : ℝ) ^ 3 < (2 : ℝ) ^ j := by
    have hratio' : (j : ℝ) ^ 3 / (2 : ℝ) ^ j < 1 / coefficient := by
      simpa only [one_div] using hratio
    simpa only [one_mul, mul_comm] using (div_lt_div_iff₀ hpow hcoefficient).mp hratio'
  calc
    (j : ℝ) * ((baseline : ℝ) + 3 * (j : ℝ) ^ 2) + ((j : ℝ) + 1)
        ≤ coefficient * (j : ℝ) ^ 3 := by
      dsimp [coefficient]
      nlinarith only [hj_one, hj_cube, hlinear]
    _ < (2 : ℝ) ^ j := hfast

/-- There are arbitrarily large positive indices with at least `3 * j` dyadic primes. -/
theorem exists_large_dyadicPrimes (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ 1 ≤ j ∧ 3 * j ≤ (dyadicPrimes j).card := by
  by_contra h
  let start := max N 1
  have hsmall : ∀ j ≥ start, (dyadicPrimes j).card ≤ 3 * j := by
    intro j hj
    have hN : N ≤ j := (le_max_left N 1).trans hj
    have hpos : 1 ≤ j := (le_max_right N 1).trans hj
    exact le_of_not_ge (fun hcard => h ⟨j, hN, hpos, hcard⟩)
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp
    (eventually_dyadic_growth (Nat.primeCounting (2 ^ start)))
  let j := max start threshold
  have hj : start ≤ j := le_max_left _ _
  have hjpos : 1 ≤ j := (le_max_right N 1).trans hj
  have hfast := hthreshold j (le_max_right _ _)
  have hlower := primeCounting_dyadic_lower hjpos
  have hupper : (Nat.primeCounting (2 ^ j) : ℝ) ≤
      (Nat.primeCounting (2 ^ start) : ℝ) + 3 * (j : ℝ) ^ 2 := by
    exact_mod_cast primeCounting_quadratic_upper hsmall hj
  have hscaled := mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  exact (not_lt_of_ge (hlower.trans (add_le_add_left hscaled _))) hfast

end D5.S3.Arith.Density.DyadicPrimeAbundance
