# Lattice point counts of a triangle

## Abstract

Barycentric coordinates identify a lattice triangle’s interior and boundary, whose lattice point counts satisfy the triangular Pick identity.

**Theorem 1.1 (Euclidean lattice sets and counting identities).**

Lean statement: `D5/S3/Arith/Lattices/LatticeTriangleCount.count_and_geometry`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/LatticeTriangleCount.count_and_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jonathan Sakunkoo, Annabella Sakunkoo, Dana Paquin (2026). *Collinear Interior Lattice Points in Triangles Satisfying B(T) ∈ {4,5}*. DOI: [10.48550/arXiv.2608.00889](https://doi.org/10.48550/arXiv.2608.00889). URL: <https://arxiv.org/abs/2608.00889v1>.

*Commentary.*

Take three integer vertices with nonzero difference determinant. The lattice sets described by strict and boundary barycentric inequalities are the preimages of the real convex hull’s interior and frontier. Both sets are finite.

The absolute difference determinant plus two equals twice the interior count plus the frontier count. A unimodular change of basis sends one edge to a horizontal edge. Counting each half-open row gives the parallelogram count. Reflection pairs the two open triangles, leaving the frontier points of the original triangle with the two non-origin vertices omitted.

The frontier count is the sum of the three gcd edge contents. The half-open edges partition the frontier lattice points, and Bézout’s identity counts each edge using its primitive lattice direction.

## References

- Truth anchor: `D5/S3/Arith/Lattices/LatticeTriangleCount.count_and_geometry`
