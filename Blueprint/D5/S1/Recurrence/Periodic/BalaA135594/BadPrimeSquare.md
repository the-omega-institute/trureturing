# Bala A135594: all bad prime-square moduli

## Abstract

Exact all prime-square obstruction to the original A135594 conjecture.

The actual normalized binomial transform from OddModes has an infinite symbolic family of pure-period counterexamples. The proof constructs the two complementary root-of-minus-one residue classes, exactly evaluates their entire lifted alternating block sums modulo the prime square, and proves the difference cannot vanish by an integer size bound. Eventual periodicity excludes every possible pure period, not just the divisors of the totient. Natural modulus reduction extends the result to every odd multiple of such a square. All endpoints direct Lean4.35 standard axioms.

**Theorem 1.1 (prime_square_difference).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.prime_square_difference`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.prime_square_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shift by the prime-square totient removes precisely the nonunit first-index modes.

**Theorem 1.2 (sum_square_blocks).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.sum_square_blocks`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.sum_square_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact bijection between indices modulo the prime square and pairs of residue-block indices.

**Theorem 1.3 (alternating_sum_odd).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.alternating_sum_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.alternating_sum_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Alternating sign sum over an odd number of terms.

**Theorem 1.4 (alternating_weighted_sum_odd).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.alternating_weighted_sum_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.alternating_weighted_sum_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact alternating first-moment formula.

**Theorem 1.5 (magnitude_mod_block).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.magnitude_mod_block`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.magnitude_mod_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Prime divisibility of a lifted mode is constant throughout its residue block.

**Theorem 1.6 (bala_lambda_cast).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_lambda_cast`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_lambda_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal integral mode base evaluates to its quadratic formula in any commutative ring.

**Theorem 1.7 (nat_cast_odd_decomposition).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.nat_cast_odd_decomposition`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.nat_cast_odd_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact natural cast of the odd-length decomposition.

**Theorem 1.8 (nat_mul_cast).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.nat_mul_cast`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.nat_mul_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Natural multiplication commutes with the cast to the ring.

**Theorem 1.9 (lambda_block_sum).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.lambda_block_sum`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.lambda_block_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact alternating sum of all lifted modes in a single prime-square block.

**Definition 1.10 (twinIndex).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.twinIndex`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.twinIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The distinct complementary residue index for a root of minus one.

**Theorem 1.11 (twin_cast).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.twin_cast`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.twin_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complementary index has the exact negative shifted residue.

**Theorem 1.12 (magnitude_root_iff).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.magnitude_root_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.magnitude_root_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Mode nonunit condition is equivalent to the square root of minus one condition.

**Theorem 1.13 (cast_index_injective).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.cast_index_injective`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.cast_index_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Indices strictly below the modulus are uniquely determined by their residue.

**Theorem 1.14 (bad_root_pair).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bad_root_pair`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bad_root_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every prime congruent to one modulo four has exactly the two complementary nonunit residue classes.

**Theorem 1.15 (twin_block_value).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.twin_block_value`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.twin_block_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two complementary blocks have equal signed contributions.

**Theorem 1.16 (bad_nonunit_block_sum).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bad_nonunit_block_sum`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bad_nonunit_block_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact total of all nonunit modes over the prime square.

**Theorem 1.17 (bala_prime_square_symbolic_counterexample).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_prime_square_symbolic_counterexample`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_prime_square_symbolic_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual normalized A135594 sequence violates its totient shift at index one for every prime congruent to one modulo four.

**Theorem 1.18 (bala_prime_square_no_pure_period).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_prime_square_no_pure_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_prime_square_no_pure_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No positive pure period exists on indices at least one for any such prime square.

**Theorem 1.19 (bala_odd_residue_reduces).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_odd_residue_reduces`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_odd_residue_reduces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized literal binomial transform commutes with reduction between odd moduli.

**Theorem 1.20 (bala_bad_odd_modulus_no_pure_period).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_bad_odd_modulus_no_pure_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_bad_odd_modulus_no_pure_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every odd modulus divisible by a prime square with prime congruent to one modulo four has no pure period on the actual source sequence.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.alternating_sum_odd`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.alternating_weighted_sum_odd`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bad_nonunit_block_sum`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bad_root_pair`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_bad_odd_modulus_no_pure_period`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_lambda_cast`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_odd_residue_reduces`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_prime_square_no_pure_period`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.bala_prime_square_symbolic_counterexample`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.cast_index_injective`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.lambda_block_sum`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.magnitude_mod_block`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.magnitude_root_iff`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.nat_cast_odd_decomposition`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.nat_mul_cast`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.prime_square_difference`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.sum_square_blocks`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.twinIndex`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.twin_block_value`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/BadPrimeSquare.twin_cast`
- Dependency: [D5/S1/Recurrence/Periodic/BalaA135594/OddModes](OddModes.md)
