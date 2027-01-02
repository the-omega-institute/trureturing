# A rank baseline independent of the alternating harmonic null

## Abstract

Unconditional principal rank defect for the literal complementary WSS matrix. This is the native finite-field step of the strengthened written density argument.

**Theorem 1.1 (The interval harmonic correction depends only on parity).**

Lean statement: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.intPower_same_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ParityRankBaseline.intPower_same_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal parity identifies the finite integer sample sets, for any reciprocal-power exponent and any endpoints.

**Theorem 1.2 (Split principal rank without the harmonic null).**

Lean statement: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.split_rank_same_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ParityRankBaseline.split_rank_same_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every same-parity split-admissible set has reduced complementary rank at most the literal split interval cardinality, for every prime at least seven of the indicated type.

**Theorem 1.3 (Inert principal rank without the harmonic null).**

Lean statement: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.inert_rank_same_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ParityRankBaseline.inert_rank_same_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every same-parity inert-admissible set has reduced complementary rank at most the literal inert interval cardinality, for every prime at least seven of the indicated type.

**Definition 1.4 (Matrix that selects rows along an index map).**

Lean statement: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.select`

*Formalization.* `D5/S3/Arith/Primes/WSS/ParityRankBaseline.select` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rectangular matrix has a single one in each selected row and zeros otherwise.

**Theorem 1.5 (Full row rank of an injective selector).**

Lean statement: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.select_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ParityRankBaseline.select_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selector multiplied by its transpose is the identity, so its rank is the number of selected indices.

**Theorem 1.6 (Ambient rank loss bound by two deleted index counts).**

Lean statement: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.rank_principal_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ParityRankBaseline.rank_principal_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two applications of the rank product lower bound show that a principal rank upper bound plus twice the number of omitted indices bounds the ambient rank.

**Theorem 1.7 (Actual rational reduction has the field companion rank).**

Lean statement: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.reduced_rank_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ParityRankBaseline.reduced_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unit-denominator conditions identify the reduced rational entries with the actual finite-field companion entries.

**Theorem 1.8 (Unconditional ambient split rank bound after exact integer scaling).**

Lean statement: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.split_scaled_ambient_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ParityRankBaseline.split_scaled_ambient_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an arbitrary ambient integer matrix having the exact diagonally scaled companion on a same-parity split-admissible principal set, the reduced ambient rank plus twice that principal size is at most the split sample cardinality plus twice the ambient size. No Wall–Sun–Sun assumption is made.

**Theorem 1.9 (Unconditional ambient inert rank bound after exact integer scaling).**

Lean statement: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.inert_scaled_ambient_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ParityRankBaseline.inert_scaled_ambient_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the inert residue class the corresponding sample-cardinality bound has the same form. Its analytic density consequence in the source-theory is written mathematics, not certified by this native module.

## References

- Truth anchor: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.inert_rank_same_parity`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.inert_scaled_ambient_rank`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.intPower_same_parity`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.rank_principal_upper`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.reduced_rank_eq`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.select`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.select_rank`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.split_rank_same_parity`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ParityRankBaseline.split_scaled_ambient_rank`
- Dependency: [D5/S3/Arith/Primes/WSS/ComplementaryIntervals](ComplementaryIntervals.md)
