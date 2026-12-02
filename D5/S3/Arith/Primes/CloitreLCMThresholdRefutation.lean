/- GID: D5/S3/Arith/Primes/CloitreLCMThresholdRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/Primes/CloitreLCMThresholdRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.NumberTheory.Bertrand]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.claim; result=D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.result; claim=D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.claim
   digest: Cloitre's permanent 1-hit stock threshold at 2 is exactly 4, refuting the universal bound 3. -/

import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Finset.Card

/-!
# Permanent 1-hit stock at modulus two

The eligible primes at the checkpoint 7 are 5 and 7. At 15 there are four
eligible primes, and Bertrand's postulate supplies a new eligible prime
at each subsequent checkpoint. Thus the least permanent threshold is four.
-/

set_option linter.style.longLine false
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Primes.CloitreLCMThresholdRefutation

/-- The primes contributing one hit to the stock of modulus p up to m. -/
def eligiblePrimes (p m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (fun q => q.Prime ∧ q ≠ 3 ∧ p ∣ q + 1)

/-- The 1-hit stock of Definition 3.5. -/
def stock (p m : ℕ) : ℕ := (eligiblePrimes p m).card

/-- An admissible permanent threshold in Definition 5.1. -/
def Admissible (p t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ k : ℕ, t ≤ k → k ≤ stock p (p ^ k - 1)

/-- The universal upper bound in Section 7.4, expressed by existence of
an admissible threshold at most three. -/
def claim : Prop :=
  ∀ p : ℕ, p.Prime → ∃ t : ℕ, t ≤ 3 ∧ Admissible p t

private theorem stock_two_three : stock 2 (2 ^ 3 - 1) = 2 := by decide

private theorem stock_two_four : stock 2 (2 ^ 4 - 1) = 4 := by decide

private theorem stock_two_step (k : ℕ) (hk : 4 ≤ k) :
    stock 2 (2 ^ k - 1) < stock 2 (2 ^ (k + 1) - 1) := by
  have hpow : 16 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨q, hq, hqlo, hqhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ k - 1) (by omega)
  have hnext : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hdvd : 2 ∣ q + 1 := by omega
  have hsub : eligiblePrimes 2 (2 ^ k - 1) ⊆ eligiblePrimes 2 (2 ^ (k + 1) - 1) := by
    intro r hr
    simp only [eligiblePrimes, Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨by omega, hr.2⟩
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset hsub).2
  refine ⟨q, ?_, ?_⟩
  · simp only [eligiblePrimes, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hq, by omega, hdvd⟩
  · simp only [eligiblePrimes, Finset.mem_filter, Finset.mem_range]
    intro h
    omega

private theorem stock_two_abundant (k : ℕ) (hk : 4 ≤ k) :
    k ≤ stock 2 (2 ^ k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => exact stock_two_four.ge
  | succ k hk ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (stock_two_step k hk))

/-- The entire set of admissible permanent thresholds at p = 2 is [4, ∞). -/
theorem admissible_two_iff (t : ℕ) : Admissible 2 t ↔ 4 ≤ t := by
  constructor
  · intro ht
    by_contra! h
    have h3 := ht.2 3 (by omega)
    rw [stock_two_three] at h3
    omega
  · intro ht
    exact ⟨by omega, fun k hk => stock_two_abundant k (ht.trans hk)⟩

/-- The universal bound three is false. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨t, ht, ha⟩ := h 2 (by decide)
  have h3 := ha.2 3 ht
  rw [stock_two_three] at h3
  omega

end D5.S3.Arith.Primes.CloitreLCMThresholdRefutation
