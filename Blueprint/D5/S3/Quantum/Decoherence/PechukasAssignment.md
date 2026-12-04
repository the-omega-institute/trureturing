# Positive assignments on the full system state space

## Abstract

For a finite-dimensional system of positive dimension, a complex-linear assignment that sends every density matrix to a positive joint matrix with the same system marginal appends a fixed environment state.

**Theorem 1.1 (Classification of positive consistent assignments).**

Lean statement: `D5/S3/Quantum/Decoherence/PechukasAssignment.positive_consistent_assignment_iff_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/PechukasAssignment.positive_consistent_assignment_iff_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the finite-dimensional system have positive dimension. Let F be a complex-linear map from the system matrices to the joint system and environment matrices. For every positive trace-one system matrix, suppose the image is positive and its system marginal equals the input. There is one positive trace-one environment matrix τ such that F(X) = X ⊗ τ for every system matrix X. Conversely, every map of this form has both properties.

Trace normalization extends positivity and consistency from density matrices to every positive semidefinite input. To see why τ is independent of the input, take a system projection P. The compression of F(P) to the complementary subspace has zero trace. Positivity forces that compression to vanish and confines F(P) to the support of P ⊗ I. Applying the same argument to I − P and then using linearity shows that F(I) commutes with every system matrix tensored with I. Its diagonal system blocks therefore coincide, and its off-diagonal system blocks vanish. The common diagonal block is τ.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/PechukasAssignment.positive_consistent_assignment_iff_product`
- Dependency: [D5/S3/Quantum/Information/PartialTraceMutualInformation](../Information/PartialTraceMutualInformation.md)
- Dependency: [D5/S3/Quantum/Reduction/PositiveRefinementRigidity](../Reduction/PositiveRefinementRigidity.md)
