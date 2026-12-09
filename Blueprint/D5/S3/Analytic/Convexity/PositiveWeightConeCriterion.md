# A finite test for strict positive-weight feasibility

## Abstract

Coordinate lifts and a strict lift of their sum characterize strict feasibility at all positive weights.

**Theorem 1.1 (Strict lifts throughout a positive cone).**

Lean statement: `D5/S3/Analytic/Convexity/PositiveWeightConeCriterion.forall_pos_lift_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Convexity/PositiveWeightConeCriterion.forall_pos_lift_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed matrix A and a finite family of vectors vᵢ, every strictly positive combination of the vᵢ has a strictly positive lift through A exactly when the unweighted sum has a strictly positive lift and each vᵢ has a nonnegative lift.

A Farkas separator for one vᵢ makes the pairing negative when its weight is sufficiently large and all other weights are one. Conversely, multiply the strict lift of the sum by the minimum weight and add the nonnegative lifts of the remaining coordinate contributions.

In the weighted cube equations, rescaling the exterior basis turns the squared axis weights into the parameters. This criterion reduces the corresponding lower-layer check with a fixed one-dimensional closed space to finitely many coordinate directions.

## References

- Truth anchor: `D5/S3/Analytic/Convexity/PositiveWeightConeCriterion.forall_pos_lift_iff`
- Dependency: [D5/S3/Analytic/Convexity/FarkasAlternative](FarkasAlternative.md)
