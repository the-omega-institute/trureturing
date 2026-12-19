# The fourth-ray intensity and the exact two-sheet ambiguity

## Abstract

The fourth-ray intensity and the exact two-sheet ambiguity

For rays u and v with column matrix U and metric H, apply Cauchy–Binet to the square products in U†HU. The determinant equals det(H) times the squared modulus of det(U). Expanding the two-by-two Hermitian determinant gives the product of the two intensities minus the squared overlap. This provides the magnitude identity for every pair on the same frame.

**Theorem 1.1 (One literal fourth ray gives an exact feasibility test).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.exact_fourth_intensity_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.exact_fourth_intensity_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three physical anchors are the two basis rays and their sum. Their intensities fix the real metric coordinate and the prescribed determinant fixes the squared imaginary coordinate. Off the real projective pencil, the fourth intensity reconstructs the signed imaginary coordinate, so its square need only match the determinant residual. On the pencil, the fourth intensity is independent of the sign and feasibility requires exactly the baseline value and a nonnegative residual. This includes zero residual and empty fibers. The separate positive-metric condition is a positive first diagonal and a positive determinant.

**Theorem 1.2 (Off-pencil intensity or one oriented anchor cycle suffices for full metric agreement).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.compare_physical_grams`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.compare_physical_grams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two metrics on the same coherent source frame, assume common diagonals and determinant and equal sum-ray and fourth-ray intensities. Full metric agreement follows if the fourth ray lies off the real pencil, or if the determinant is nonzero and the imaginary anchor cycles agree. On a source frame contained in the real pencil the distinct reflected sheets have equal intensities and squared edge magnitudes.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.compare_physical_grams`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.exact_fourth_intensity_fiber`
