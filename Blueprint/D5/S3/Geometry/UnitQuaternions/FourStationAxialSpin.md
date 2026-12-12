# The axial Spin of a four-station return

## Abstract

The signed four-station Hamilton return measures the oriented volume along its endpoint axis.

**Theorem 1.1 (Signed endpoint projection).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin.raw_axialDot`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin.raw_axialDot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start at the unit quaternion and visit a, b, c before returning by the direct arc. Multiply the left Hamilton factors with the later factors on the left. The imaginary part of this unnormalized product dotted with Im(c) is twice 1 + Re(c) times the oriented determinant of Im(a), Im(b), Im(c). The proof splits the return into two fans. The two adjacent factors on the common diagonal multiply to the real scalar 2(1 + Re(b)). At the antipodal middle station the return factors into two pure imaginary differences and its axial projection vanishes.

**Theorem 1.2 (Normalization of the return).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin.rawReturn_normSq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin.rawReturn_normSq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each edge factor has squared norm twice one plus the signed overlap. Multiplication of the four factors gives the exact product of these normalizers, including the direct return edge.

**Theorem 1.3 (The normalized axial square).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin.axialComponent_sq_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin.axialComponent_sq_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The endpoint direction is Im(c) divided by its positive norm. Normalizing the return and this direction leaves the squared axial component times four times the direct deficit and the three shifted leg overlaps equal to the oriented volume squared. This is the four-vertex identity used for the four-station spectral comparison.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin.axialComponent_sq_mul`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin.rawReturn_normSq`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin.raw_axialDot`
