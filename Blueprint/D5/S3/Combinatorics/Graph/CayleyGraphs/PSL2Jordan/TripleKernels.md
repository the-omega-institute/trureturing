# Centered triple kernels

## Abstract

Centered triple kernels

**Theorem 1.1 (The equality kernel).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.equalityKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.equalityKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite set of size n, the equality kernel is n times the all-equal indicator minus the three pairwise equality indicators plus 2/n.

**Definition 1.2 (Mean-zero functions).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.MeanZero`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.MeanZero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The parameter space is the kernel of the linear map that sums all coordinates.

**Theorem 1.3 (Dimension of the parameter space).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.finrank_meanZero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.finrank_meanZero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty index type over a field, summation is onto because one can prescribe the value at a single coordinate. Its kernel has dimension one less than the number of coordinates.

**Theorem 1.4 (The two-kernel span).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.kernel_span`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.kernel_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For cyclic centered kernels constant on each signed triple class, the zero mean equations leave two parameters, the equality and signed coefficients.

**Theorem 1.5 (Third-coordinate contraction).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.contractPair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.contractPair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two triple kernels send a pair of mean-zero functions to the sum of their third-coordinate contractions.

**Theorem 1.6 (Recovering the two-copy block).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.two_copy_block_of_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.two_copy_block_of_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pairing the image kernels with the equality and signed kernels recovers the coefficients in their two-dimensional span. Contraction identifies the resulting block on two copies of the mean-zero space.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.MeanZero`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.contractPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.equalityKernel`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.finrank_meanZero`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.kernel_span`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.two_copy_block_of_coefficients`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra](LinearAlgebra.md)
