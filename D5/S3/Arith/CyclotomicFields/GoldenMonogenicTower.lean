/- GID: D5/S3/Arith/CyclotomicFields/GoldenMonogenicTower
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenMonogenicTower
   mirror-E: none(waiver:finite-monomial-quotient-arithmetic)
   anchors: []
   utility: none
   digest: Exact two-monomial quotient dimension and prime-power matrix lift arithmetic. -/
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

open Polynomial
namespace D5.S3.Arith.CyclotomicFields.GoldenMonogenicTower

theorem two_monomial_ideal {K : Type*} [Field K] (a b : ℕ) :
    Ideal.span ({(X:K[X])^a, X^b}:Set K[X]) =
    Ideal.span ({(X:K[X])^(min a b)}:Set K[X]) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ h)
    · exact Ideal.span_mono (by simp)
  · have h' : b ≤ a := by omega
    rw [min_eq_right h']
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ h')
      · exact Ideal.subset_span (by simp)
    · exact Ideal.span_mono (by simp)

theorem two_monomial_finrank {K : Type*} [Field K] (a b : ℕ) :
    Module.finrank K (K[X] ⧸ Ideal.span ({(X:K[X])^a, X^b}:Set K[X])) = min a b := by
  rw [two_monomial_ideal, finrank_quotient_span_eq_natDegree, Polynomial.natDegree_X_pow]

theorem lift_power_term (p j : ℕ) (hj : 3 ≤ j) : p^3 ∣ p^j := pow_dvd_pow p hj

theorem lift_last_term (p : ℕ) (hp : 3 ≤ p) : p^2 ∣ p^(p-1) :=
  pow_dvd_pow p (by omega)

theorem lift_middle_term (p j c : ℕ) (hj : 2 ≤ j) (hc : p ∣ c) :
    p^3 ∣ c*p^j := by
  have h : p^2 ∣ p^j := pow_dvd_pow p hj
  convert Nat.mul_dvd_mul hc h using 1
  rw [pow_succ, mul_comm]

theorem two_monomial_rank_saturation {K : Type*} [Field K] (a b : ℕ) (h : a ≤ b) :
    Module.finrank K (K[X] ⧸ Ideal.span ({(X:K[X])^a, X^b}:Set K[X])) = a := by
  rw [two_monomial_finrank, min_eq_left h]

theorem cyclotomic_power_char {K : Type*} [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (r : ℕ) :
    (1+(X:K[X]))^(p^r) = 1+X^(p^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ p r, pow_mul, ih, add_pow_char _ _ p, one_pow, ← pow_mul]

theorem cyclotomic_rank {K : Type*} [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (lam r : ℕ) :
    Module.finrank K
      (K[X] ⧸ Ideal.span ({(X:K[X])^lam, (1+X)^(p^r)-1}:Set K[X])) =
      min lam (p^r) := by
  have h : (1+(X:K[X]))^(p^r)-1 = X^(p^r) := by
    rw [cyclotomic_power_char p r]
    ring
  rw [h, two_monomial_finrank]

end D5.S3.Arith.CyclotomicFields.GoldenMonogenicTower
