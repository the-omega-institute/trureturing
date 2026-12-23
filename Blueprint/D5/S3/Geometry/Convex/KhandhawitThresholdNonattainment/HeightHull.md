# Hull rigidity from height equality

## Abstract

Equality in the normalized height bound determines the hull from four points.

**Theorem 1.1 (Hull of the segment endpoints and two triangle vertices).**

Lean statement: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/HeightHull.normalized_height_hull_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/HeightHull.normalized_height_hull_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume 15/32 < a < 1/2 and 0 < θ < π/12, and put b = (1 − a)/2. A compact convex set K contains (0, 0), (cos φ, −sin φ), a translated axis-aligned a by b rectangle, and the side-1/2 equilateral triangle labeled T₁, T₂, T₃ counterclockwise, with T₁T₂ directed at θ − φ. If the area of K equals (a sin φ + b cos φ)/2 and a sin φ + b cos φ = cos(π/6 − θ)/2, then K is exactly the convex hull of the two segment endpoints, T₁, and T₃.

## References

- Truth anchor: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/HeightHull.normalized_height_hull_eq`
- Dependency: [D5/S3/Analytic/Torsion/PlanarFanPolynomialApproximation](../../../Analytic/Torsion/PlanarFanPolynomialApproximation.md)
