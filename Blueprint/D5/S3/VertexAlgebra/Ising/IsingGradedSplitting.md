# Graded Splitting for One Ising Axis

## Abstract

Orthogonal highest-weight extraction and algebraic cyclic coverage for a graded Ising action.

Let L(n) be a family of complex linear endomorphisms indexed by the integers. In the splitting and coverage theorems, the carrier is a complex inner-product space with subspaces G(e) indexed by integer degrees. The shift law sends G(e) to G(e − n) under L(n), and the adjoint law pairs L(n) with L(−n).

**Definition 1.1 (Highest-weight vector).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.IsHighestWeight`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.IsHighestWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A vector x of weight h is nonzero, satisfies L(0)x = h·x, and is killed by every positive mode.

**Definition 1.2 (Ising cubic condition).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.HasIsingCubic`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.HasIsingCubic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every highest weight h satisfies h(2h − 1)(16h − 1) = 0.

**Definition 1.3 (Invariant submodule).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.IsInvariant`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.IsInvariant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A submodule is invariant if every integer mode preserves it.

**Definition 1.4 (Cyclic submodule).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.cyclic`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.cyclic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the intersection of all invariant submodules containing the given vector.

**Theorem 1.5 (Orthogonal splitting in one grade).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.highestWeight_orthogonal_split`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.highestWeight_orthogonal_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume G(d) is finite dimensional, the shift and adjoint laws hold, U is invariant and contains G(e) for every e < d, and L satisfies the Ising cubic. In G(d), let K = U ∩ G(d) and R = Kᗮ. Then K and R are complementary, every positive mode kills R, and R has an orthonormal basis of highest-weight vectors with weights 0, 1/2, or 1/16. Every vector of G(d) is a sum of a vector of K and a linear combination of that basis.

**Definition 1.6 (Homogeneous highest-weight generators).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.GradedHighestWeights`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.GradedHighestWeights` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use vectors in a nonnegative integer grade that have highest weight 0, 1/2, or 1/16.

**Theorem 1.7 (Cyclic coverage).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.exists_finite_sum_cyclic`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.exists_finite_sum_cyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every nonnegative grade is finite dimensional, negative grades vanish, the nonnegative grades algebraically span the carrier, the shift and adjoint laws hold, and L satisfies the Ising cubic. Each vector is a finitely supported sum indexed by the homogeneous highest-weight generators, with each summand in its generator’s cyclic submodule.

**Theorem 1.8 (Cubic for the actual odd modes).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.hasIsingCubic_negative`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.hasIsingCubic_negative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume lattice data with unit Gram determinant, positive definite real Gram matrix, rank 24, and no norm-two charges. For B(a,a) = 4 and s² = 1, the actual odd axis modes satisfy the Ising cubic. Applying L(1) to the first-descendant constraint gives the cubic on each nonzero highest-weight vector. See `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_null_constraint`.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.GradedHighestWeights`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.HasIsingCubic`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.IsHighestWeight`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.IsInvariant`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.cyclic`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.exists_finite_sum_cyclic`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.hasIsingCubic_negative`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingGradedSplitting.highestWeight_orthogonal_split`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_null_constraint`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight](../TwistedGround/Orbifold/FixedSourceIsingHighestWeight.md)
