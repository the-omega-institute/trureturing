# Bala A135594: complete corrected period classification

## Abstract

Complete corrected original A135594 pure-period conjecture.

The original normalized binomial transform is exactly the integral operator sequence, with no integrality assumption. Every positive modulus admits a pure period from index one precisely when it has no prime-square divisor whose prime is congruent to one modulo four; every nondyadic modulus has its totient as an eventual period, pure on the good class, and every dyadic modulus has least positive period equal to that modulus. The actual prime-square family is symbolically refuted and the local periods combine by exact CRT. All endpoints direct Lean4.35 standard axioms. The explicit eventual onset bound in this final declaration is the modulus; sharper prime-power onset conditions are present in OddModes and OddClassification.

**Definition 1.1 (PowerTwo).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.PowerTwo`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.PowerTwo` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Positive modulus is a power of two, including the zeroth power.

**Theorem 1.2 (bala_integer_dyadic_pure).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_dyadic_pure`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_dyadic_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual integer sequence is purely periodic from zero at every dyadic modulus.

**Theorem 1.3 (bala_integer_dyadic_least).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_dyadic_least`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_dyadic_least` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every power of two is exactly the least positive period of the actual integer sequence.

**Theorem 1.4 (dyadic_part_totient_divides).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.dyadic_part_totient_divides`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.dyadic_part_totient_divides` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For mixed modulus with odd part greater than one, the totient is divisible by its entire dyadic part.

**Theorem 1.5 (int_cast_crt).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.int_cast_crt`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.int_cast_crt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact integer residue equality assembled by the Chinese remainder ring equivalence.

**Theorem 1.6 (odd_period_multiple_from).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.odd_period_multiple_from`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.odd_period_multiple_from` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every multiple of an eventual odd totient period is a period beyond the onset.

**Theorem 1.7 (dyadic_shift_multiple_from).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.dyadic_shift_multiple_from`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.dyadic_shift_multiple_from` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every multiple of a dyadic modulus is a pure period at that modulus.

**Theorem 1.8 (mixed_period_from_odd).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.mixed_period_from_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.mixed_period_from_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combine dyadic pure periodicity with the odd-part period via CRT.

**Theorem 1.9 (bala_integer_nondyadic_eventual_period).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_nondyadic_eventual_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_nondyadic_eventual_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Totient is an eventual period at every nondyadic positive modulus from at latest the index equal to the modulus.

**Theorem 1.10 (bala_integer_bad_no_pure_period).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_bad_no_pure_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_bad_no_pure_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No pure period from index one exists at any positive modulus containing a bad prime square.

**Theorem 1.11 (bala_integer_good_nondyadic_pure).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_good_nondyadic_pure`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_good_nondyadic_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The totient is a pure period at every good nondyadic positive modulus.

**Theorem 1.12 (bala_integer_pure_iff).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_pure_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_pure_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A pure positive period on indices at least one exists iff no bad prime square divides the positive modulus.

**Theorem 1.13 (bala_A135594_complete_corrected_periods).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_A135594_complete_corrected_periods`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_A135594_complete_corrected_periods` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete corrected period classification of the actual integer A135594 sequence at every positive modulus, including pure existence iff, nondyadic eventual and good pure totient periods, and dyadic least period.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.PowerTwo`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_A135594_complete_corrected_periods`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_bad_no_pure_period`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_dyadic_least`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_dyadic_pure`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_good_nondyadic_pure`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_nondyadic_eventual_period`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.bala_integer_pure_iff`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.dyadic_part_totient_divides`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.dyadic_shift_multiple_from`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.int_cast_crt`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.mixed_period_from_odd`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification.odd_period_multiple_from`
- Dependency: [D5/S1/Recurrence/Periodic/BalaA135594/DyadicPeriods](DyadicPeriods.md)
- Dependency: [D5/S1/Recurrence/Periodic/BalaA135594/OddClassification](OddClassification.md)
