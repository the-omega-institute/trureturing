/- GID: D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix
   generality: G
   mirror-B: D5/B/S3/Arith/CompleteSets/AgamaOddPrimePrefix
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Associated, mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Data.Nat.PrimeFin]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.eitherClaim; result=D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.result; claim=D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.eitherClaim
   digest: The first 93 odd primes refute both source versions of Agama's Conjecture 3.1. -/

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.PrimeFin

/-!
# Agama's Conjecture 3.1

The first 93 odd primes end at 491 and sum to 21035 = 5 × 7 × 601.
Their product has no factor 601. The sum is composite and has three
distinct prime divisors, each of exponent one.

Theophilus Agama, *Complete sets*, Definition 3.1 and Conjecture 3.1.
Both arXiv versions (1802.05124v1 and v2, pp. 2 and 5) print the index
`p ∣ L` in the prime-divisor count. The journal version (Indian J. Pure
Appl. Math. 51 (2020), pp. 818 and 822, DOI 10.1007/s13226-020-0433-5)
prints `p ∥ L`, counting the primes whose exponent in `L` is exactly one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.CompleteSets.AgamaOddPrimePrefix

open scoped BigOperators

/-- A strictly increasing enumeration of all odd primes through its last entry. -/
private def IsOddPrimePrefix (ps : List ℕ) (last : ℕ) : Prop :=
  ps.head? = some 3 ∧ ps.getLast? = some last ∧
    ps.Pairwise (· < ·) ∧ ∀ p : ℕ, p ∈ ps ↔ p.Prime ∧ Odd p ∧ p ≤ last

/-- The arXiv Conjecture 3.1, with ω counting distinct prime divisors. -/
def claim : Prop :=
  ∀ (ps : List ℕ) (last : ℕ), IsOddPrimePrefix ps last → Odd ps.length →
    ((∑ p ∈ ps.toFinset, (p : ℤ)) ∣ (∏ p ∈ ps.toFinset, (p : ℤ))) ∨
      (∑ p ∈ ps.toFinset, p).Prime ∨ (∑ p ∈ ps.toFinset, p).primeFactors.card = 2

/-- The journal Conjecture 3.1 counts primes dividing the sum to exponent one. -/
def journalClaim : Prop :=
  ∀ (ps : List ℕ) (last : ℕ), IsOddPrimePrefix ps last → Odd ps.length →
    ((∑ p ∈ ps.toFinset, (p : ℤ)) ∣ (∏ p ∈ ps.toFinset, (p : ℤ))) ∨
      (∑ p ∈ ps.toFinset, p).Prime ∨
      ((∑ p ∈ ps.toFinset, p).primeFactors.filter
        (fun q => ¬ q ^ 2 ∣ (∑ p ∈ ps.toFinset, p))).card = 2

/-- The disjunction of the two source statements of the same conjecture. -/
def eitherClaim : Prop := claim ∨ journalClaim

/-- The first 93 odd primes, listed in increasing order. -/
private def prefix93 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
    131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
    211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
    293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
    389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
    479, 487, 491]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix93_certificate :
    prefix93 = (List.range 492).filter (fun p => decide (p.Prime ∧ p % 2 = 1)) := by
  decide

private theorem prefix93_isOddPrimePrefix : IsOddPrimePrefix prefix93 491 := by
  refine ⟨by decide, by decide, by decide, fun p => ?_⟩
  rw [prefix93_certificate]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.odd_iff,
    Nat.lt_succ_iff, and_comm, and_assoc]

private theorem prefix93_sum : (∑ p ∈ prefix93.toFinset, p) = 21035 := by
  rw [List.sum_toFinset _ prefix93_isOddPrimePrefix.2.2.1.nodup, List.map_id']
  rfl

set_option maxRecDepth 8192 in
private theorem prime601 : Nat.Prime 601 := by decide

private theorem prefix93_sum_primeFactors :
    (∑ p ∈ prefix93.toFinset, p).primeFactors = {5, 7, 601} := by
  rw [prefix93_sum]
  change (5 * 7 * 601 : ℕ).primeFactors = {5, 7, 601}
  rw [Nat.primeFactors_mul (a := 5 * 7) (b := 601) (by decide) (by decide),
    Nat.primeFactors_mul (a := 5) (b := 7) (by decide) (by decide),
    Nat.prime_five.primeFactors, (show Nat.Prime 7 by decide).primeFactors,
    prime601.primeFactors]
  decide

private theorem prefix93_incomplete :
    ¬ (∑ p ∈ prefix93.toFinset, (p : ℤ)) ∣ (∏ p ∈ prefix93.toFinset, (p : ℤ)) := by
  rw [← Nat.cast_prod, ← Nat.cast_sum, Int.natCast_dvd_natCast]
  intro h
  have dividesSum : 601 ∣ (∑ p ∈ prefix93.toFinset, p) := by
    rw [prefix93_sum]
    exact ⟨35, rfl⟩
  obtain ⟨p, hp, hdiv⟩ :=
    (prime601.prime.dvd_finsetProd_iff (fun p => p)).mp (dvd_trans dividesSum h)
  have ⟨hpPrime, _, hpBound⟩ :=
    (prefix93_isOddPrimePrefix.2.2.2 p).mp (List.mem_toFinset.mp hp)
  exact (by decide : ¬ 601 ≤ 491) ((Nat.le_of_dvd hpPrime.pos hdiv).trans hpBound)

private theorem prefix93_sum_not_prime : ¬ (∑ p ∈ prefix93.toFinset, p).Prime := by
  rw [prefix93_sum]
  exact Nat.not_prime_of_dvd_of_lt (show 5 ∣ 21035 from ⟨4207, rfl⟩) (by decide) (by decide)

/-- The same odd-prime prefix refutes the arXiv and journal trichotomies. -/
theorem result : ¬ eitherClaim := by
  intro hclaim
  have oddLength : Odd prefix93.length := ⟨46, rfl⟩
  rcases hclaim with arxiv | journal
  · rcases arxiv prefix93 491 prefix93_isOddPrimePrefix oddLength with complete | prime | count
    · exact prefix93_incomplete complete
    · exact prefix93_sum_not_prime prime
    · rw [prefix93_sum_primeFactors] at count
      exact (by decide : ({5, 7, 601} : Finset ℕ).card ≠ 2) count
  · rcases journal prefix93 491 prefix93_isOddPrimePrefix oddLength with complete | prime | count
    · exact prefix93_incomplete complete
    · exact prefix93_sum_not_prime prime
    · rw [prefix93_sum_primeFactors, prefix93_sum] at count
      exact (by decide : (({5, 7, 601} : Finset ℕ).filter
        (fun q => ¬ q ^ 2 ∣ 21035)).card ≠ 2) count

end D5.S3.Arith.CompleteSets.AgamaOddPrimePrefix
