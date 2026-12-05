# Closed linear families of the two-sheet beat

## Abstract

A nonzero rational space of symmetric payload matrices is closed under squaring and stable under dephasing in the three vertex frames exactly when it is cut out by one partition of the frame vectors in each vertex frame and that family is closed under squaring.

The three vertex frames are the axis frame and the two half-integer frames of the 24-cell, each written as four orthonormal rational vectors. For a relation r_a on the vectors of each frame a, the family of r is the set of symmetric rational four-by-four matrices whose diagonal in frame a takes equal values on related vectors. The setting is Quantum Geometry, Appendix J.5.3.

**Theorem 1.1 (Classification of closed linear families).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64ClosedFamilies.closed_family_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64ClosedFamilies.closed_family_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a rational retention c ≠ 1. A subspace U of rational four-by-four matrices consists of symmetric matrices, is nonzero, is closed under squaring and is stable under dephasing with retention c in each vertex frame exactly when U is the family of an equivalence relation on each frame and that family is closed under squaring.

Dephasing with c ≠ 1 splits U into its trace part and its three frame projections, because distinct vertex frames are mutually unbiased. Closure under squaring then makes the diagonal part in each frame a unital algebra of rational functions on four points, and every such algebra consists of the functions constant on the blocks of a partition.

The span of I and P + P′ for two matrices of the square in different rows and columns is closed under squaring but not under dephasing, so the stability condition cannot be dropped.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64ClosedFamilies.closed_family_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare](Klein64NineMatrixSquare.md)
