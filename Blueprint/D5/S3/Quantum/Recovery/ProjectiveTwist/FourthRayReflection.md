# The fourth-ray intensity and the exact two-sheet ambiguity

## Abstract

The fourth-ray intensity and the exact two-sheet ambiguity

**Theorem 1.1 (The six edge magnitudes follow from fixed intensities and determinant).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.edge_magnitude_determined`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.edge_magnitude_determined` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two literal complex rays, the squared metric overlap is the product of their intensities minus the determinant times the squared source wedge. Thus every edge magnitude is already fixed by the intensities and determinant on the same actual frame.

**Theorem 1.2 (One literal fourth ray gives an exact feasibility test).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.exact_fourth_intensity_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.exact_fourth_intensity_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three physical anchors are the two basis rays and their sum. Their intensities fix the real metric coordinate and the prescribed determinant fixes the squared imaginary coordinate. Off the real projective pencil, the fourth intensity reconstructs the signed imaginary coordinate, so its square need only match the determinant residual. On the pencil, the fourth intensity is independent of the sign and feasibility requires exactly the baseline value and a nonnegative residual. This includes zero residual and empty fibers.

**Theorem 1.3 (Off-pencil intensity or one oriented anchor cycle suffices for full metric agreement).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.compare_physical_grams`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.compare_physical_grams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When both Gram arrays come from metrics on the same coherent source frame, either scalar signature distinguishes the reflected sheets; the imaginary anchor cycle changes sign and has scale equal to the determinant. On the real pencil even all squared edge magnitudes cannot replace this oriented information. This does not reconstruct an arbitrary target as a metric on the source frame, or impose stationarity.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.compare_physical_grams`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.edge_magnitude_determined`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.exact_fourth_intensity_fiber`
