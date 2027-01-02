# Complementary finite-field rank

## Abstract

Exact reduction and rank factorization for the complementary rational WSS harmonic matrix.

**Definition 1.1 (Prime-unit rational denominator).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.good`

*Formalization.* `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.good` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The denominator of the reduced rational number has nonzero residue modulo p.

**Theorem 1.2 (Finite rational sum reduction).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.cast_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.cast_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rational reduction commutes with this finite sum when every summand has a prime-unit denominator.

**Definition 1.3 (Actual complementary finite field sum).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.fieldS`

*Formalization.* `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.fieldS` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The summand is the denominator coefficient multiplied by the reciprocal of the absolute signed integer numerator, raised to the given power.

**Theorem 1.4 (Actual reciprocal-power sum transport).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.cast_S`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.cast_S` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the stated numerator units, the literal rational harmonic sum in ComplementaryDeterminant reduces to the finite field sum.

**Theorem 1.5 (Actual companion matrix reduction).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.cast_companion`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.cast_companion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational matrix entry reduces exactly to the field entry under the corresponding unit conditions; no arbitrary choice of fraction representation is involved.

**Theorem 1.6 (Split parity thresholds discharge the harmonic poles).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_units`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_units` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The specified split-prime class and odd/even bounds imply nonzero residues for all actual harmonic denominators.

**Theorem 1.7 (Inert parity thresholds discharge the harmonic poles).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_units`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_units` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The specified inert-prime class and odd/even bounds imply nonzero residues for all actual harmonic denominators.

**Theorem 1.8 (Split shifted denominators are units).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_interval_units`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_interval_units` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual even interval and admissible threshold imply nonzero residues of both shifted arguments.

**Theorem 1.9 (Inert shifted denominators are units).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_interval_units`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_interval_units` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual even interval and admissible threshold imply nonzero residues of both shifted arguments.

**Theorem 1.10 (Split matrix divided-difference denominator is a unit).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_gap_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_gap_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct admissible labels have nonzero difference of squares in the finite prime field.

**Theorem 1.11 (Inert matrix divided-difference denominator is a unit).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_gap_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_gap_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct admissible labels have nonzero difference of squares in the finite prime field.

**Theorem 1.12 (Rectangular complementary kernel factorization).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.actual_field_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.actual_field_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The E/O diagonal and divided-difference identities give the exact matrix product when the two explicit finite boundary identities share a common first-power correction.

**Theorem 1.13 (Rank bound for the actual rational matrix reduction).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.actual_reduced_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.actual_reduced_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factorization and exact rational reduction bound the rank by the interval cardinality; the boundary identities remain explicit hypotheses at this layer.

**Theorem 1.14 (Conditional split-prime rank bound).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No separate pole or factorization hypotheses remain. Only the explicit first- and second-power boundary-sum identities are premises at this layer.

**Theorem 1.15 (Conditional inert-prime rank bound).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No separate pole or factorization hypotheses remain. The independent interval theorem supplies the finite boundary identities from the alternating harmonic hypothesis.

## References

- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.actual_field_factorization`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.actual_reduced_rank`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.cast_S`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.cast_companion`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.cast_sum`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.fieldS`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.good`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_gap_unit`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_interval_units`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_rank`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.inert_units`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_gap_unit`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_interval_units`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_rank`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryFieldRank.split_units`
- Dependency: [D5/S3/Arith/Primes/WSS/ComplementaryDeterminant](ComplementaryDeterminant.md)
