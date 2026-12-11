# Centered triple kernels

## Abstract

Centered triple kernels

**Definition 1.1 (The equality kernel).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.equalityKernel`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.equalityKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On a finite set of size n, over a coefficient field K, take n times the all-equal indicator minus the three pairwise equality indicators plus 2/n.

**Definition 1.2 (Mean-zero functions).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.MeanZero`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.MeanZero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite index type and a coefficient field K, the mean-zero space is the kernel of the linear map summing all coordinates.

**Theorem 1.3 (Dimension of the parameter space).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.finrank_meanZero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.finrank_meanZero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty finite index type over a coefficient field, summation is onto because one can prescribe the value at a single coordinate. Its kernel has dimension one less than the number of coordinates.

**Theorem 1.4 (The two-kernel span).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.kernel_span`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.kernel_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be a finite index type and K a field in which |X| and 2 are nonzero. Suppose T is zero on repetitions and takes values ±1 on distinct triples. Both T and f are cyclic and have zero third-coordinate sums. Suppose f is constant on the diagonal, on the pattern a = b ≠ c, and on each sign class of distinct triples. Then f is a linear combination of the equality kernel and T. The conclusion gives existence of coefficients and allows degenerate spans.

**Definition 1.5 (Third-coordinate contraction).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.contractPair`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.contractPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite index type X and a coefficient field K, two triple kernels send a pair of mean-zero functions on X to the sum of their third-coordinate contractions, a function on X × X.

**Theorem 1.6 (Recovering the two-copy block).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.two_copy_block_of_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.two_copy_block_of_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a coefficient field K, suppose |X|, 2 and N = |X|(|X|−1)(|X|−2) are nonzero in K. The signing kernel T is cyclic, centered in its third coordinate, zero on repeats, valued in ±1 on distinct triples, and changes sign under the first-coordinate swap. If the images of the equality and signing kernels under the pair operator are cyclic, centered and constant on the required equality and sign classes, their four pairings give the block on the contracted copies when they are N times the entries (d,dε,−dε,−d).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.MeanZero`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.contractPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.equalityKernel`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.finrank_meanZero`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.kernel_span`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.two_copy_block_of_coefficients`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra](LinearAlgebra.md)
