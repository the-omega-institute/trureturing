# Bala A135594: complete odd-modulus period classification

## Abstract

Complete actual A135594 odd-modulus classification.

The actual normalized binomial transform has eventual totient period at every odd modulus. It is purely periodic from index one exactly when no prime square with prime congruent to one modulo four divides the modulus. The proof combines exact prime-power identities via prime-factorization divisibility; the previously verified all-bad-square obstruction supplies the converse. All endpoints direct Lean4.35 standard axioms.

**Theorem 1.1 (zmod_eq_of_prime_power_reductions).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.zmod_eq_of_prime_power_reductions`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.zmod_eq_of_prime_power_reductions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact equality reconstruction from all prime-power divisors of the modulus.

**Theorem 1.2 (prime_power_multiple_period).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.prime_power_multiple_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.prime_power_multiple_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every multiple of a local prime-power totient period is a period under the appropriate onset or unit conditions.

**Theorem 1.3 (odd_modulus_period_from_local).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.odd_modulus_period_from_local`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.odd_modulus_period_from_local` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Local prime-power period identities combine via factorization divisibility and totient divisibility.

**Theorem 1.4 (bala_odd_modulus_eventual_period).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.bala_odd_modulus_eventual_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.bala_odd_modulus_eventual_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every odd modulus has eventual period its totient from at latest the index equal to the modulus; the local lemma gives the sharper prime-power onset condition.

**Definition 1.5 (BadOdd).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.BadOdd`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.BadOdd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Odd-modulus obstruction predicate: an odd prime congruent to one modulo four has its square dividing the modulus.

**Theorem 1.6 (bala_good_odd_modulus_pure).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.bala_good_odd_modulus_pure`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.bala_good_odd_modulus_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every odd modulus free of bad prime squares has pure totient period from index one.

**Theorem 1.7 (bala_odd_modulus_pure_iff).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.bala_odd_modulus_pure_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.bala_odd_modulus_pure_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete original odd-modulus classification: a positive pure period from index one exists if and only if no bad prime square divides the modulus.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.BadOdd`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.bala_good_odd_modulus_pure`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.bala_odd_modulus_eventual_period`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.bala_odd_modulus_pure_iff`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.odd_modulus_period_from_local`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.prime_power_multiple_period`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/OddClassification.zmod_eq_of_prime_power_reductions`
- Dependency: [D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare](BadPrimeSquare.md)
