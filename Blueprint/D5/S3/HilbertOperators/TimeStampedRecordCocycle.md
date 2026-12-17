# Continuous time-stamped record cocycle

## Abstract

Exact record balance and causal restart supply a continuous time-stamped isometric evolution on past-record subspaces.

**Theorem 1.1 (Norm-preserving record continuation).**

Lean statement: `D5/S3/HilbertOperators/TimeStampedRecordCocycle.continuous_record_cocycle`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/TimeStampedRecordCocycle.continuous_record_cocycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two complex inner-product spaces carry the system and its records. The past projections are symmetric, nested and strongly continuous. The forward system cocycle is strongly continuous on ordered times. The linear record maps have interval support, exact squared norm balance and the causal restart identity.

The extended step retains the past projection of the initial record and appends the new record. Its squared norm equals the initial system norm squared plus the squared norm of the initial past record. It maps into the final past subspace, has the past projection on the diagonal, and composes at all ordered times.

Record continuity is a derived conclusion. Comparing two nearby intervals with their common larger interval bounds the record difference by the short-interval norm defect and the system-vector displacement, together with the norm defect at the other endpoint. The extended step is jointly strongly continuous on ordered times.

The coupled marked radiation model supplies the record maps through its outgoing boundary traces weighted by the inverse square root of the outgoing speed. The analytic trace existence, support, restart and norm law enter as hypotheses.

## References

- Truth anchor: `D5/S3/HilbertOperators/TimeStampedRecordCocycle.continuous_record_cocycle`
