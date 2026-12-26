# Stable true-face hyperideal angle numerator identities

## Abstract

Stable true-face hyperideal angle numerator identities.

**Theorem 1.1 (Factor all four adjacent angle numerators).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.adjacent_numerator_factors`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.adjacent_numerator_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each adjacent numerator factors through the same target-edge vanishing factor. These are identities in the six true face-order raw cosh variables.

**Theorem 1.2 (Cancel the positive target sinh in the Gram denominator).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.sinh_gram_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.sinh_gram_cancellation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact ordinary-domain Gram identity factors the angle denominator into a nonnegative target sinh and the Gram square root. The stated hypotheses supply the signs needed for square-root factorization.

**Theorem 1.3 (Normalize the four adjacent angle numerators with stable factors).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.normalized_adjacent_factors`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.normalized_adjacent_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The adjacent factors are divided by positive face determinants and the Gram square root, without subtraction of nearly equal raw numerators. This algebraic normalization is not a differentiability theorem or a native interval certificate.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.adjacent_numerator_factors`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.normalized_adjacent_factors`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.sinh_gram_cancellation`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCorner](CFMPPhysicalCorner.md)
