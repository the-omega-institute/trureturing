# Product barycenters on a common positive-time orbit

## Abstract

A dense common positive-time orbit realizes the two marginal means and every cross product exactly.

**Theorem 1.1 (Full-support probability from a stretched law).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.exists_full_support_of_stretched_finite_law`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.exists_full_support_of_stretched_finite_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a compact space, let a full-support probability measure give zero mean to a continuous finite-dimensional real moment map. Suppose a finite probability law gives mean λ times a target, with λ > 1. Mix the finite law with weight 1/λ and the zero-mean law with weight 1−1/λ. The result has the prescribed target mean and positive mass on every nonempty open set.

**Definition 1.2 (Marginal and cross coordinates).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.coordinates`

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.coordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For coordinate sets I and J, concatenate the two marginal vectors and the I × J vector of all coordinate products.

**Theorem 1.3 (An exact law at finitely many common positive times).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.product_barycenter_positive_time_law`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.product_barycenter_positive_time_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a curve indexed by real time have dense strictly positive image in a product of two compact spaces with full-support Borel probabilities. For continuous real coordinate maps with finite coordinate sets I and J, take the product probability. Its barycenter in the concatenated coordinates consists of the two marginal means and all products of these means.

Center the moment map at that barycenter. The full support of the product probability puts zero in the intrinsic interior of the closed convex hull. Density and invariance of intrinsic interior under convex closure put the barycenter in the convex hull of strictly positive-time values.

An affinely independent positive convex representation uses at most |I|+|J|+|I||J|+1 = (|I|+1)(|J|+1) points. Choose a positive time for each point. Distinct moment points force distinct times.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.coordinates`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.exists_full_support_of_stretched_finite_law`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.product_barycenter_positive_time_law`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveOrbitTransfer](PositiveOrbitTransfer.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveTimeConvexity](PositiveTimeConvexity.md)
