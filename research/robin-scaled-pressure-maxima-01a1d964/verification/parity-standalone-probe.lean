/- GID: D5/S3/Weil/Analytic/Parity/MoebiusOddFloor
   generality: G
   mirror-B: D5/B/S3/Weil/Analytic/Parity/MoebiusOddFloor
   mirror-E: none(waiver:analytic-finite-identity)
   anchors: []
   utility: none
   digest: The Möbius convolution of the real odd-floor kernel is a two-step function. -/

module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import OmegaBuild.Commands

/-! The finite arithmetic cancellation underlying the causal parity kernel. -/

compile_only_with_mathlib

namespace D5.S3.Weil.Analytic.Parity

open Finset ArithmeticFunction

private theorem moebius_floor_sum (N B : ℕ) (hNB : N ≤ B) :
    (∑ n ∈ Ioc 0 B, moebius n * (↑(N / n) : ℤ)) = if 0 < N then 1 else 0 := by
  calc
    _ = ∑ n ∈ Ioc 0 N, moebius n * (↑(N / n) : ℤ) := by
      symm
      apply sum_subset
      · intro n hn
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hNB⟩
      · intro n hn hnot
        have hlt : N < n := by
          have := (mem_Ioc.mp hn).1
          by_contra! hn'
          exact hnot (mem_Ioc.mpr ⟨this, hn'⟩)
        simp [Nat.div_eq_of_lt hlt]
    _ = _ := by
      rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum moebius,
        ArithmeticFunction.moebius_mul_coe_zeta]
      simp [ArithmeticFunction.one_apply, Nat.succ_le_iff]

private theorem div_parity_as_floor_difference (N n : ℕ) :
    (↑((N / n) % 2) : ℤ) = ↑(N / n) - 2 * ↑((N / 2) / n) := by
  have hdivision : N / n / 2 = N / 2 / n := by
    simp only [Nat.div_div_eq_div_mul, Nat.mul_comm n 2]
  have hcast : (↑((N / n) % 2) : ℤ) + 2 * ↑(N / n / 2) = ↑(N / n) := by
    exact_mod_cast Nat.mod_add_div (N / n) 2
  rw [hdivision] at hcast
  omega

/-- At every real height, Möbius summation against the odd floor of the
quotient has just the two jumps at one and two. -/
public theorem sum_moebius_odd_floor (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, moebius n * (↑(⌊x / (n : ℝ)⌋₊ % 2) : ℤ)) =
      (if 1 ≤ x then 1 else 0) - 2 * (if 2 ≤ x then 1 else 0) := by
  let N := ⌊x⌋₊
  have h_one : 0 < N ↔ (1 : ℝ) ≤ x := by
    change 1 ≤ ⌊x⌋₊ ↔ (1 : ℝ) ≤ x
    simpa using Nat.le_floor_iff' (a := x) (n := 1) (by decide)
  have h_two : 0 < N / 2 ↔ (2 : ℝ) ≤ x := by
    change 1 ≤ N / 2 ↔ (2 : ℝ) ≤ x
    rw [Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ)), one_mul]
    simpa [N] using Nat.le_floor_iff' (a := x) (n := 2) (by decide)
  simp_rw [Nat.floor_div_natCast, div_parity_as_floor_difference, mul_sub,
    show ∀ a b : ℤ, a * (2 * b) = 2 * (a * b) from fun a b ↦ by ring, sum_sub_distrib, ← mul_sum]
  change (∑ n ∈ Ioc 0 N, moebius n * (↑(N / n) : ℤ)) -
    2 * (∑ n ∈ Ioc 0 N, moebius n * (↑((N / 2) / n) : ℤ)) = _
  simp only [moebius_floor_sum N N le_rfl, moebius_floor_sum (N / 2) N (Nat.div_le_self _ _),
    h_one, h_two]

#print axioms sum_moebius_odd_floor

end D5.S3.Weil.Analytic.Parity
