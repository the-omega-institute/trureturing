# An exact order-eleven rational complete-positivity obstruction

## Abstract

RationalCPOrderEleven

The explicit order-eleven integer matrix compresses the cycle-and-event covariance construction of Schubr, Quadratic fields in weighted and ordinary completely positive factorizations (28 December 2026, DOI 10.5281/zenodo.25738220). The module verifies nonexistence of every finite-width nonnegative rational Gram decomposition, not just one failed factor search. The real nonnegative factor witness, rank and width claims are separate written and exact-replay results. The general rational complete-positivity conjecture had already been disproved, so this smaller order is not a second general conjecture settlement.

**Definition 1.1 (Literal order-eleven integer-valued rational Gram target).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness`

*Formalization.* `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The eleven coordinates are the two event rows, six cycle rows, and three response rows. All entries are exact rationals; no decimal approximations occur.

**Theorem 1.2 (The actual parity nulls hold on every factor atom).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_parity_null`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_parity_null` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expanding the literal Gram gives zero squared norms for both parity nulls. Hence every finite rational Gram representation satisfies both row identities at every column.

**Theorem 1.3 (Exact alternating covariance of the two masked cycle branches).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_cycle_branch`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_cycle_branch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal nonadjacent zero moments force products to vanish columnwise for nonnegative factors. Conditional event masks and both parity nulls derive the six-cycle alternating edge masses, with no restriction on factor width.

**Theorem 1.4 (Literal response moments survive branch masking).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_mask_response`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_mask_response` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original matrix cross moments are preserved by the matching event masks because inactive responses vanish on the opposite event and all cycle coordinates vanish when both events vanish.

**Theorem 1.5 (The two covariance forms require an irrational parameter).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderEleven.rational_covariance_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderEleven.rational_covariance_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative quadratic forms on rational test vectors force a positive scalar with square three sixteenths, contradicting the irrationality of the square root of three.

**Theorem 1.6 (No finite nonnegative rational Gram of the literal matrix).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderEleven.no_rational_gram`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderEleven.no_rational_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An arbitrary finite nonnegative rational factor of the literal target yields the two exact covariance forms by sum-of-squares positivity, and therefore an impossible rational scalar. This kernel theorem is the arbitrary-width nonfactorization half; the real-factor witness is supplied separately in the written proof and exact rational-pair replay.

**Theorem 1.7 (No nonnegative rational matrix factor of any finite width).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPOrderEleven.no_nonnegative_rational_matrix_factor`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPOrderEleven.no_nonnegative_rational_matrix_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The standard mathlib matrix multiplication formulation states that every entrywise nonnegative rational matrix with eleven rows and any finite column type has Gram product different from the target. This reduces the actual product entries to the verified arbitrary-width Gram statement.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderEleven.no_nonnegative_rational_matrix_factor`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderEleven.no_rational_gram`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderEleven.rational_covariance_impossible`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_cycle_branch`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_mask_response`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPOrderEleven.witness_parity_null`
