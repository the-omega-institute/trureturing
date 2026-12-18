/- GID: D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded
   generality: G
   mirror-B: D5/B/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Totient]
   utility: none
   digest: For each positive integer alpha, the sporadic sets along positive multiples of alpha have arbitrarily large finite subsets. -/

/-
admission_basis: open-problem-resolution (#45398; Proved)
-/

import D5.S3.Arith.Density.DyadicPrimeAbundance
import D5.S3.Arith.Factorization.TotientSupportSumFibers
import Mathlib.Data.Int.GCD

set_option autoImplicit false

open Finset
open scoped BigOperators
open D5.S3.Arith.Factorization.TotientSupportSumFibers
open D5.S3.Arith.Density.DyadicPrimeAbundance

namespace D5.S3.Arith.Factorization.BelbachirSporadicTotientUnbounded

/-- Sum of the totients of the distinct prime divisors, as in equation (4). -/
def supportSumInt (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, (p.totient : ℤ)

private theorem supportSum_cast (n : ℕ) : (supportSum n : ℤ) = supportSumInt n := by
  unfold supportSum supportSumInt
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)]

/-- Matching condition of the paper, Theorem 4.2. -/
def MatchedModulus (c α : ℤ) (m : ℕ) : Prop :=
  2 ≤ m ∧ (m.totient : ℤ) = α ∧ c = -α * supportSumInt m

/-- Exact sporadic set F of Theorem 4.4 and Question 9.1. -/
def F (c α : ℤ) : Set ℕ :=
  {n | 4 ≤ n ∧ ¬ n.Prime ∧ (n.totient : ℤ) = c + α * supportSumInt n ∧
    ¬ ∃ m p : ℕ, MatchedModulus c α m ∧ p.Prime ∧ ¬ p ∣ m ∧ n = m*p}

private theorem positive_c_no_matched_modulus {c α : ℤ} (hc : 0 < c) (hα : 0 < α) (m : ℕ) :
    ¬ MatchedModulus c α m := by
  intro h
  have hsum : 0 ≤ supportSumInt m := by
    rw [← supportSum_cast]
    exact Int.natCast_nonneg _
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) hsum
  rw [← h.2.2] at hnonpos
  omega

private theorem mem_F_of_positive_iff {c α : ℤ} (hc : 0 < c) (hα : 0 < α) (n : ℕ) :
    n ∈ F c α ↔ 4 ≤ n ∧ ¬ n.Prime ∧ (n.totient : ℤ) = c + α * supportSumInt n := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨hn, hnp, heq⟩
    exact ⟨hn, hnp, heq, fun ⟨m, _, hm, _⟩ => positive_c_no_matched_modulus hc hα m hm⟩

/-- Smooth base on a dyadic interval, before the pigeonhole step. -/
private theorem dyadic_base_support {α k : ℕ} (hα : 0 < α) (hm : 3 ≤ 2^k)
    (hαm : α ≤ 2^k) :
    (α * (2 * 2^k)^2).primeFactors ⊆ Nat.primesLE (2^k) := by
  have heq : 2 * (2:ℕ)^k = 2^(k+1) := by rw [pow_succ, mul_comm]
  have hpow : (2 * (2:ℕ)^k)^2 ≠ 0 := by positivity
  rw [Nat.primeFactors_mul hα.ne' hpow, Nat.primeFactors_pow _ (by decide),
    heq, Nat.primeFactors_pow _ (by omega), Nat.prime_two.primeFactors]
  apply union_subset
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hαm, Nat.prime_of_mem_primeFactors hp⟩
  · intro p hp
    have he := mem_singleton.mp hp
    subst p
    exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩

/-- The finite bridge. Input is one dyadic interval of the specified density. -/
private theorem dyadic_witnesses {α K j : ℕ} (hα : 0 < α) (hj : 1 ≤ j)
    (hm : 3 ≤ 2^(j-1)) (hαm : α ≤ 2^(j-1)) (hK : K ≤ 2^j)
    (hdensity : 3*j ≤ (dyadicPrimes j).card) :
    ∃ c : ℤ, 0 < c ∧ (α : ℤ) ∣ c ∧ ∃ W : Finset ℕ,
      K ≤ W.card ∧ ∀ n ∈ W, n ∈ F c (α : ℤ) := by
  let m := 2^(j-1)
  let X := 2*m
  let B := α * X^2
  have hX : X = 2^j := by
    dsimp [X, m]
    have hj' : j = (j-1)+1 := by omega
    conv_rhs => rw [hj']
    rw [pow_succ, mul_comm]
  have hBp : 0 < B := by dsimp [B, X, m]; positivity
  have hBs : B.primeFactors ⊆ Nat.primesLE m :=
    dyadic_base_support hα hm hαm
  have hcount : X^2 * K ≤ 2^(upperPrimes m).card := by
    have hd : 3*j ≤ (upperPrimes m).card := by
      unfold upperPrimes
      change 3*j ≤ (Nat.primesLE X \ Nat.primesLE m).card
      simpa only [hX, m, dyadicPrimes] using hdensity
    calc
      X^2 * K ≤ X^2 * X := Nat.mul_le_mul_left _ (hX ▸ hK)
      _ = 2^(3*j) := by rw [hX, pow_two, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hd
  obtain ⟨s, hs, W, hW, hw⟩ := exists_large_fiber hm hBp hBs hcount
  let V := commonTotient B m
  have hV : B ≤ V := le_commonTotient
  have hlt : α*s < V := calc
    α*s < B := Nat.mul_lt_mul_of_pos_left hs hα
    _ ≤ V := hV
  let c : ℤ := (V : ℤ) - (α : ℤ) * (s : ℤ)
  have hc : 0 < c := by
    have hlt' : (α : ℤ) * (s : ℤ) < (V : ℤ) := by exact_mod_cast hlt
    dsimp [c]
    omega
  have hdivV : (α : ℤ) ∣ (V : ℤ) := by
    have hd : α ∣ V := by
      unfold V commonTotient B
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right α _) _) _
    exact_mod_cast hd
  have hdiv : (α : ℤ) ∣ c := dvd_sub hdivV (dvd_mul_right _ _)
  have hαZ : (0 : ℤ) < (α : ℤ) := by exact_mod_cast hα
  refine ⟨c, hc, hdiv, W, hW, ?_⟩
  intro n hn
  obtain ⟨hge, hnp, htot, hsum⟩ := hw n hn
  apply (mem_F_of_positive_iff hc hαZ n).mpr
  refine ⟨hge, hnp, ?_⟩
  rw [← supportSum_cast, hsum, htot]
  change (V : ℤ) = c + (α : ℤ) * (s : ℤ)
  dsimp [c]
  ring

/-- For every positive integer parameter and every finite bound, a positive multiple
has at least that many distinct sporadic composite solutions, with fixed gcd. -/
theorem result (α : ℤ) (hα : 0 < α) (K : ℕ) :
    ∃ c : ℤ, 0 < c ∧ α ∣ c ∧ (Int.gcd c α : ℤ) = α ∧
      ∃ W : Finset ℕ, K ≤ W.card ∧ ∀ n ∈ W, n ∈ F c α := by
  let a := α.toNat
  have ha_cast : (a : ℤ) = α := Int.toNat_of_nonneg hα.le
  have ha : 0 < a := by omega
  let N := max (max a K) 3 + 1
  obtain ⟨j, hjN, hj, hdensity⟩ := exists_large_dyadicPrimes N
  have hbound : max (max a K) 3 ≤ j - 1 := by
    dsimp [N] at hjN
    omega
  have hexp : j - 1 < 2 ^ (j - 1) := Nat.lt_two_pow_self
  have hm : 3 ≤ 2 ^ (j - 1) := (le_max_right _ _).trans (hbound.trans hexp.le)
  have ham : a ≤ 2 ^ (j - 1) :=
    (le_max_left a K).trans ((le_max_left _ 3).trans (hbound.trans hexp.le))
  have hK : K ≤ 2 ^ j :=
    (le_max_right a K).trans ((le_max_left _ 3).trans
      (hbound.trans ((Nat.sub_le j 1).trans Nat.lt_two_pow_self.le)))
  obtain ⟨c, hc, hdiv, W, hW, hw⟩ := dyadic_witnesses ha hj hm ham hK hdensity
  rw [ha_cast] at hdiv hw
  exact ⟨c, hc, hdiv, Int.gcd_eq_right hα.le hdiv, W, hW, hw⟩

end D5.S3.Arith.Factorization.BelbachirSporadicTotientUnbounded
