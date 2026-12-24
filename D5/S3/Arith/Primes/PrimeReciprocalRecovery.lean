/- GID: D5/S3/Arith/Primes/PrimeReciprocalRecovery
   generality: I
   mirror-B: D5/B/S3/Arith/Primes/PrimeReciprocalRecovery
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A finite set of primes is recovered from the denominator of its reciprocal sum. -/

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.Rat

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Primes.PrimeReciprocalRecovery

private theorem add_den_eq (a b : ℚ) (h : a.den.Coprime b.den) :
    (a + b).den = a.den * b.den := by
  apply Nat.dvd_antisymm (Rat.add_den_dvd a b)
  apply h.mul_dvd_of_dvd_of_dvd
  · apply h.dvd_of_dvd_mul_right
    simpa using Rat.sub_den_dvd (a + b) b
  · apply h.symm.dvd_of_dvd_mul_right
    simpa using Rat.sub_den_dvd (a + b) a

/-- Distinct prime denominators survive reduction of the entire sum. -/
theorem reciprocal_sum_den (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (p : ℚ)⁻¹).den = ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h : p.Prime := hs p (Finset.mem_insert_self _ _)
    have ht : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hi : ((p : ℚ)⁻¹).den = p := by
      rw [Rat.den_inv_of_ne_zero (by exact_mod_cast h.ne_zero)]
      simp
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply h.coprime_iff_not_dvd.mpr
      intro hd
      have hn : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (ht q hq).ne_zero
      exact hp (Nat.primeFactors_prod ht ▸ (Nat.mem_primeFactors.mpr ⟨h, hd, hn⟩))
    rw [Finset.sum_insert hp, Finset.prod_insert hp, add_den_eq, hi, ih ht]
    rwa [hi, ih ht]

/-- In particular the leading coefficient in the two-prime extension count
determines the finite exceptional set, including when it is empty. -/
theorem reciprocal_sum_injective (s t : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (he : (∑ p ∈ s, (p : ℚ)⁻¹) = ∑ p ∈ t, (p : ℚ)⁻¹) : s = t := by
  have hd := congrArg Rat.den he
  rw [reciprocal_sum_den s hs, reciprocal_sum_den t ht] at hd
  exact (Nat.primeFactors_prod hs).symm.trans
    ((congrArg Nat.primeFactors hd).trans (Nat.primeFactors_prod ht))

end D5.S3.Arith.Primes.PrimeReciprocalRecovery
