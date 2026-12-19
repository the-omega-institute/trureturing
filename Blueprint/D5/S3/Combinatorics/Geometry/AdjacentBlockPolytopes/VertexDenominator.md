# Vertex denominator and lattice Gorensteinness

## Abstract

Retained capacities determine the exact denominator and the ordinary lattice Gorenstein class.

**Theorem 1.1 (Lattice convex hull).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_convexHull`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_convexHull` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

A dilation is the convex hull of finitely many integer points exactly when every extreme point has integral coordinates. Boundedness makes the integral extreme set finite.

**Theorem 1.2 (Exact denominator).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_denominator_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_denominator_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

A positive integer dilation has integral vertices exactly when its scale is a multiple of the denominator. The denominator is the least common multiple of the retained rational denominators. It doubles when all cyclic edges are retained, the number of blocks is odd, the all-tight scaled heights are feasible, and the total scaled capacity is odd. The bound on every retained edge is attained at an extreme point of its exposed face.

**Theorem 1.3 (Ordinary lattice Gorenstein classification).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeGorenstein_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeGorenstein_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

A polytope is lattice Gorenstein exactly when all retained capacities equal a positive divisor of twice the block size plus one and the retained graph avoids the full odd cycle. For a full odd cycle and this constant capacity, half that capacity in every block is a feasible nonintegral vertex height.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_convexHull`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_denominator_dvd`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeGorenstein_iff`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation](IntegerTranslation.md)
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights](TightHeights.md)
