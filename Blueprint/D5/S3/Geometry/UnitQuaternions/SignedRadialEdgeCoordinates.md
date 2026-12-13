# Signed radial edge coordinates

## Abstract

The signed edge in the north-axis chart has exact real and axial coefficients.

**Theorem 1.1 (Real and oriented area coefficients).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/SignedRadialEdgeCoordinates.radial_edge_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/SignedRadialEdgeCoordinates.radial_edge_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use pure unit stations and the unit k axis as the pole. The ordered raw product for the return from the pole through v and w has real part twice one plus the two axial coordinates and their dot product. Its axial part is twice the signed planar determinant of v followed by w. The other imaginary coordinates vanish. The factorization uses the unit square relations before any chart normalization or division.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/SignedRadialEdgeCoordinates.radial_edge_coordinates`
