# Ternary kernel bases from equal-image subsets

## Abstract

Differences of subset indicators in a common matrix-image fiber characterize ternary kernel bases.

Kranthi Priya and Sivakumar ask in arXiv:2611.08244v1, Problem 1.1, which finite simple graphs have a basis of the real adjacency null space with entries in the alphabet {−1, 0, 1}. The empty kernel admits the empty basis.

**Theorem 1.1 (The span of all ternary kernel vectors).**

$$TernaryBasis(L) \iff W = \ker L$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TernaryKernelFibers.hasTernaryBasis_iff_span_eq_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A ternary basis spans the kernel. Conversely, if the ternary kernel vectors span, an independent subset with the same span gives a finite basis.

**Theorem 1.2 (The rectangular fiber criterion).**

$$TernaryBasis(A) \iff FiberSpan(A) = \ker A$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TernaryKernelFibers.hasTernaryBasis_iff_fiberDirections` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real matrix on finite row and column types, send each column subset to the image of its real indicator. The difference of two indicators in one fiber is ternary and belongs to the kernel. In the other direction, the positive and negative supports of a ternary kernel vector give a pair with equal images, and the difference of their indicators recovers the vector. The kernel has a ternary basis exactly when these differences span it.

**Theorem 1.3 (The neighborhood-count criterion).**

$$TernaryBasis(A) \iff EqualCountSpan(G) = \ker A$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TernaryKernelFibers.hasTernaryBasis_iff_neighborCounts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each vertex, multiplication of the adjacency matrix by a subset indicator counts its neighbors in the subset. The basis property is therefore equivalent to the equal-count differences spanning the real adjacency kernel. This is an exact decision characterization for every finite simple graph. A descriptive structural classification remains open.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/TernaryKernelFibers.hasTernaryBasis_iff_fiberDirections`
- Truth anchor: `D5/S3/Combinatorics/Graph/TernaryKernelFibers.hasTernaryBasis_iff_neighborCounts`
- Truth anchor: `D5/S3/Combinatorics/Graph/TernaryKernelFibers.hasTernaryBasis_iff_span_eq_top`
