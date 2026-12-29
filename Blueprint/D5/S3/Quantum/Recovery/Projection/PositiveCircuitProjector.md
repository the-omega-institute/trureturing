# Positive circuit projector block rigidity

## Abstract

PositiveCircuitProjector

**Definition 1.1 (Fixed point in finite coordinates).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.Fixed`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.Fixed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A coordinatewise fixed point is specified by the finite weighted row sums.

**Definition 1.2 (Finite idempotent).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.Idempotent`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.Idempotent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite product has every entry equal to the original coefficient.

**Theorem 1.3 (Idempotent positive support is transitive).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.support_transitive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.support_transitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative coefficients and a positive two-step route force a positive direct coefficient by idempotence.

**Theorem 1.4 (Positive fixed vector forces reflexive support).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.support_reflexive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.support_reflexive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A symmetric nonnegative idempotent with a strictly positive fixed vector has strictly positive diagonal entries.

**Theorem 1.5 (Strictly positive block fixed vectors proportional).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.positive_fixed_proportional`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.positive_fixed_proportional` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any fixed vector of a strictly positive finite matrix is proportional to a given positive fixed vector, by minimum ratio and zero-sum exclusion.

**Theorem 1.6 (Strictly positive idempotent columns proportional).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.positive_idempotent_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.positive_idempotent_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every pair of columns of a strictly positive idempotent are proportional.

**Theorem 1.7 (Nonnegative symmetric idempotent block columns).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.nonnegative_idempotent_block_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.nonnegative_idempotent_block_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive-connected pair of columns, the exact cross multiplication holds even when other components vanish.

**Theorem 1.8 (Positive-connected columns share support).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.support_columns_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.support_columns_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two positively linked columns of a nonnegative symmetric idempotent have the same support.

**Theorem 1.9 (Exact rank-one block factor).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.block_outer_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.block_outer_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positively linked pair the coefficient is the product of their anchor-column entries divided by the positive anchor diagonal.

**Theorem 1.10 (Nonnegative ray projection terms).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.nonnegative_ray_projection`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.nonnegative_ray_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A sum of normalized rank-one terms from nonnegative rays is entrywise nonnegative; disjoint support makes this the projector in the written theorem.

**Theorem 1.11 (Mathlib fixed vector correspondence).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.fixed_iff_mulVec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.fixed_iff_mulVec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite coordinate fixed point predicate is equivalent to the usual Mathlib matrix-vector equality.

**Theorem 1.12 (Mathlib idempotent correspondence).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.idempotent_iff_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.idempotent_iff_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite coordinate idempotence is equivalent to the usual Mathlib matrix product equality.

**Theorem 1.13 (Mathlib matrix projector block formula).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.matrix_positive_projector_block`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.matrix_positive_projector_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative symmetric idempotent Mathlib matrix has the exact rank-one factor formula for its positively connected columns. The recovery row CP consequence remains written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.Fixed`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.Idempotent`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.block_outer_product`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.fixed_iff_mulVec`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.idempotent_iff_mul`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.matrix_positive_projector_block`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.nonnegative_idempotent_block_columns`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.nonnegative_ray_projection`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.positive_fixed_proportional`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.positive_idempotent_columns`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.support_columns_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.support_reflexive`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PositiveCircuitProjector.support_transitive`
- Dependency: [D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone](IncidenceRecoveryCone.md)
