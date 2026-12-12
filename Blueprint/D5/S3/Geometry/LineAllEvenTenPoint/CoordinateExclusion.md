# The ten-point line-all-even exclusion

## Abstract

No ten-point line-all-even set spans real three-space

**Theorem 1.1 (A spanning ten-point set has an odd direction).**

Lean statement: `D5/S3/Geometry/LineAllEvenTenPoint/CoordinateExclusion.no_spanning_tenPoint_lineAllEven_fin3`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/LineAllEvenTenPoint/CoordinateExclusion.no_spanning_tenPoint_lineAllEven_fin3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Kalmanovich; Gabriel Nivasch (2026). *Line-all-even sets in all dimensions*. URL: <https://arxiv.org/html/2612.11566v1>.

*Commentary.*

Let S be a finite set of ten distinct points of real three-space with full affine span. For a nonzero vector d, the image of S modulo the real span of d counts precisely the parallel lines in direction d that meet S. For at least one direction this count is odd.

The proof transports S by a linear equivalence to a product model. A direction with a three-point fiber yields an eight-point planar projection with a marked point. If the mark is in the last four ranks, negating the first coordinate reverses the ranks and moves the mark into the first four. The quotient and lift conditions place the resulting planar sweep in a filtered exact search. Its mark and schedule select one of 1476 checked determinant systems. The lifted geometry supplies the zero and strictly positive rows, including the marked midpoint constraint where required. The certificate cancels their weighted sum, giving a contradiction.

Problem 5.1 asks for the exact minimum. The exclusion and the paper's cardinality parity observation together give a lower bound of twelve. The forty-point construction is the upper bound reported by the paper.

## References

- Truth anchor: `D5/S3/Geometry/LineAllEvenTenPoint/CoordinateExclusion.no_spanning_tenPoint_lineAllEven_fin3`
