/- GID: D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix
   generality: G
   mirror-B: D5/B/S3/Arith/CompleteSets/AgamaOddPrimePrefix
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Data.Nat.PrimeFin]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.claim; result=D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.result; claim=D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.claim
   digest: The first 37 odd primes refute all three alternatives of Agama's Conjecture 3.1. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.PrimeFin

/-!
# Agama's Conjecture 3.1

The first 37 odd primes end at 163. Their sum is 2745 and has three
distinct prime factors. The sum is divisible by 9, while the product
of the distinct primes has residue 3 modulo 9.

Source: Theophilus Agama, *Complete sets*, arXiv:1802.05124v2,
Definition 3.1 (p. 2) and Conjecture 3.1 (p. 5).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.CompleteSets.AgamaOddPrimePrefix

open scoped BigOperators

/-- A strictly increasing enumeration of all odd primes through its last entry. -/
private def IsOddPrimePrefix (ps : List ℕ) (last : ℕ) : Prop :=
  ps.head? = some 3 ∧ ps.getLast? = some last ∧
    ps.Pairwise (· < ·) ∧ ∀ p : ℕ, p ∈ ps ↔ p.Prime ∧ Odd p ∧ p ≤ last

/-- Conjecture 3.1, with ω counting distinct prime divisors. -/
def claim : Prop :=
  ∀ (ps : List ℕ) (last : ℕ), IsOddPrimePrefix ps last → Odd ps.length →
    ((∑ p ∈ ps.toFinset, (p : ℤ)) ∣ (∏ p ∈ ps.toFinset, (p : ℤ))) ∨
      (∑ p ∈ ps.toFinset, p).Prime ∨ (∑ p ∈ ps.toFinset, p).primeFactors.card = 2

/-- The first 37 odd primes, listed in increasing order. -/
private def prefix37 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem prefix37_certificate :
    prefix37 = (List.range 164).filter (fun p => decide (p.Prime ∧ p % 2 = 1)) := by
  decide

private theorem prefix37_isOddPrimePrefix : IsOddPrimePrefix prefix37 163 := by
  refine ⟨by decide, by decide, by decide, fun p => ?_⟩
  rw [prefix37_certificate]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.odd_iff,
    Nat.lt_succ_iff, and_comm, and_assoc]

private theorem prefix37_sum : (∑ p ∈ prefix37.toFinset, p) = 2745 := by
  rw [List.sum_toFinset _ prefix37_isOddPrimePrefix.2.2.1.nodup, List.map_id']
  rfl

private theorem prefix37_sum_dvd_nine : 9 ∣ (∑ p ∈ prefix37.toFinset, p) := by
  rw [prefix37_sum]
  exact ⟨305, rfl⟩

private theorem prefix37_product_mod_nine : (∏ p ∈ prefix37.toFinset, p) % 9 = 3 := by
  rw [List.prod_toFinset _ prefix37_isOddPrimePrefix.2.2.1.nodup, List.map_id']
  rfl

private theorem prefix37_sum_primeFactors :
    (∑ p ∈ prefix37.toFinset, p).primeFactors = {3, 5, 61} := by
  rw [prefix37_sum]
  change (3 ^ 2 * 5 * 61 : ℕ).primeFactors = {3, 5, 61}
  rw [Nat.primeFactors_mul (a := 3 ^ 2 * 5) (b := 61) (by decide) (by decide),
    Nat.primeFactors_mul (a := 3 ^ 2) (b := 5) (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) Nat.prime_three,
    Nat.prime_five.primeFactors, (show Nat.Prime 61 by decide).primeFactors]
  decide

private theorem prefix37_sum_omega : (∑ p ∈ prefix37.toFinset, p).primeFactors.card = 3 := by
  rw [prefix37_sum_primeFactors]
  decide

private theorem prefix37_incomplete :
    ¬ (∑ p ∈ prefix37.toFinset, (p : ℤ)) ∣ (∏ p ∈ prefix37.toFinset, (p : ℤ)) := by
  rw [← Nat.cast_prod, ← Nat.cast_sum, Int.natCast_dvd_natCast]
  intro h
  have hd := Nat.dvd_trans prefix37_sum_dvd_nine h
  rw [Nat.dvd_iff_mod_eq_zero, prefix37_product_mod_nine] at hd
  exact (by decide : (3 : ℕ) ≠ 0) hd

private theorem prefix37_sum_not_prime : ¬ (∑ p ∈ prefix37.toFinset, p).Prime :=
  Nat.not_prime_of_dvd_of_lt prefix37_sum_dvd_nine (by decide) (by rw [prefix37_sum]; decide)

theorem result : ¬ claim := by
  intro hclaim
  have hOdd : Odd prefix37.length := ⟨18, rfl⟩
  rcases hclaim prefix37 163 prefix37_isOddPrimePrefix hOdd with complete | prime | twoFactors
  · exact prefix37_incomplete complete
  · exact prefix37_sum_not_prime prime
  · rw [prefix37_sum_omega] at twoFactors
    exact (by decide : (3 : ℕ) ≠ 2) twoFactors

end D5.S3.Arith.CompleteSets.AgamaOddPrimePrefix
