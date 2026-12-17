# Rational exclusion of critical local-right trace coincidences

## Abstract

Rational middle-to-outer half-angle ratios cannot realize the critical trace discriminant.

**Theorem 1.1 (Nonvanishing of the rational critical discriminant).**

Lean statement: `D5/S3/Geometry/WrappedGyroscope/RationalCriticalTraceObstruction.critical_discriminant_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/RationalCriticalTraceObstruction.critical_discriminant_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive rational ratios A and B with sum below one, vanishing of the discriminant yields a rational point on a cubic curve. Its rational substitution gives a right triangle of area one. The proof establishes the square-area contradiction by clearing denominators, reducing to primitive integer Pythagorean triples, and infinite descent on the positive integer hypotenuse.

**Theorem 1.2 (Positive square discriminant and denominator separation).**

Lean statement: `D5/S3/Geometry/WrappedGyroscope/RationalCriticalTraceObstruction.square_discriminant_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/RationalCriticalTraceObstruction.square_discriminant_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the discriminant is a rational square it is strictly positive. Clearing the two ratio denominators produces a positive integer, so the magnitude of its rational square root is bounded below by the reciprocal product of the reduced denominators.

## References

- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/RationalCriticalTraceObstruction.critical_discriminant_ne_zero`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/RationalCriticalTraceObstruction.square_discriminant_separation`
- Dependency: [D5/S3/Geometry/WrappedGyroscope/CayleySharedLegGap](CayleySharedLegGap.md)
