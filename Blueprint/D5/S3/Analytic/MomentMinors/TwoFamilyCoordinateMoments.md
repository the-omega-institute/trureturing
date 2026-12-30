# Recovery of two weighted coordinate families

## Abstract

One cubic slice and quadratic cross moments determine the unordered weighted pair when the slice is nonsingular and both source weights are nonzero.

**Theorem 1.1 (Recovery from a single cubic slice).**

Lean statement: `D5/S3/Analytic/MomentMinors/TwoFamilyCoordinateMoments.recover`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/TwoFamilyCoordinateMoments.recover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose two coordinates where the two real families form a nonsingular two-by-two matrix. The weights of these families are nonzero real numbers. Compare their quadratic coordinate readings and the quadratic sums with either chosen coordinate. Compare cubic readings only on the two chosen coordinates and their signed sum and difference. Agreement determines the two families and their weights up to simultaneous exchange. The index type can be infinite, and the comparison weights may be arbitrary real numbers.

Polarization gives the two quadratic rows and the cubics of the selected slice. The determinant of a contracted cubic matrix minus a multiple of the quadratic matrix factors into the two projected coordinates shifted by that multiple. The coordinate projections give two unordered pairs. The sum projection aligns them, including the case where one coordinate is shared.

The quadratic matrix on the slice determines the two aligned weights. Each remaining coordinate then solves two linear equations using the quadratic cross moments with the chosen coordinates. The same nonzero minor supplies uniqueness at every index.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/TwoFamilyCoordinateMoments.recover`
