# Dimensions of subspace trajectories

## Abstract

Successive trajectory constraints have nonincreasing dimension losses.

An invertible linear map e acts on vectors by iteration. The n-th trajectory space contains the vectors whose iterates from time zero through time n lie in U.

**Theorem 1.1 (Successive dimension losses).**

Lean statement: `D5/S3/LinearAlgebra/InvariantTrajectoryDimensions.trajectory_finrank_convex`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/InvariantTrajectoryDimensions.trajectory_finrank_convex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A trajectory space and its image under e lie in the preceding space. Their intersection is the image of the following space. Applying the dimension formula bounds each dimension loss by the previous one.

**Theorem 1.2 (Dimension after a first loss of one).**

Lean statement: `D5/S3/LinearAlgebra/InvariantTrajectoryDimensions.trajectory_finrank_of_initial_drop_one`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/InvariantTrajectoryDimensions.trajectory_finrank_of_initial_drop_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If U contains no nonzero e-invariant subspace, each nonzero trajectory space strictly decreases at the following step. A first loss of one therefore forces a loss of one at every step until the trajectory space vanishes.

For a seven-space in a degree-fifteen finite field extension, take e to be multiplication by a scalar of degree fifteen. Any nonzero invariant space would be a vector space over the extension field. A six-dimensional scalar intersection therefore forces the trajectory dimensions 7, 6, 5, 4, 3, 2, 1, 0.

## References

- Truth anchor: `D5/S3/LinearAlgebra/InvariantTrajectoryDimensions.trajectory_finrank_convex`
- Truth anchor: `D5/S3/LinearAlgebra/InvariantTrajectoryDimensions.trajectory_finrank_of_initial_drop_one`
