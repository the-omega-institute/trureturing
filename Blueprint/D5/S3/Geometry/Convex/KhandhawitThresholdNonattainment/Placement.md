# Placement in rectangle coordinates

## Abstract

Rectangle coordinates preserve area, and fixed-segment isometries transfer the four angle lifts.

**Theorem 1.1 (Geometric data in rectangle coordinates).**

Lean statement: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement.representative_supplier`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement.representative_supplier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative side lengths a and b and arbitrary triangle and rectangle translations, rotate the hull through −φ, where φ is the rectangle angle. In real product coordinates the image is compact and convex with the original Lebesgue area. It contains (0, 0), (cos φ, −sin φ), the transformed equilateral triangle of side 1/2 with first edge directed at θ − φ, and the axis-aligned a by b box at the transformed rectangle base point.

**Theorem 1.2 (Area-preserving transfer of the four physical lifts).**

Lean statement: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement.physical_lifts`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement.physical_lifts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the rectangle and triangle angles are one of (φ, θ), (φ, θ + π/3), (π − φ, π/3 − θ), and (π − φ, 2π/3 − θ). For every placement at that pair there is a placement at (φ, θ) with the same hull area. A measure-preserving affine isometry carries the representative hull onto the given hull and preserves the fixed unit segment as a set.

## References

- Truth anchor: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement.physical_lifts`
- Truth anchor: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement.representative_supplier`
