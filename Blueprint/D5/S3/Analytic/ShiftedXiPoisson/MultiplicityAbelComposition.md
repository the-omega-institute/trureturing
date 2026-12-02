# Recovering an integrated multiplicity profile

## Abstract

Abel composition for the Nyman multiplicity profile

**Theorem 1.1 (Two Abel integrations).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityAbelComposition.transform_transform`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityAbelComposition.transform_transform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unnormalized Abel transform integrates from zero to the observation depth with the inverse square root of the distance to that depth. For a real input integrable on the open interval from zero to z, applying the transform twice at z gives π times the ordinary integral.

Integrate the product of the two square-root kernels over the middle coordinate between the input and z. Affine normalization gives the beta integral at (1/2, 1/2), with value π. Integrability of the absolute value of the input gives integrability on the triangle. Hence the inner Abel integral is integrable for almost every intermediate depth, and Fubini's theorem gives the composition law. Changes to the input on null sets preserve the conclusion.

**Theorem 1.2 (Applying the composition to the multiplicity profile).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityAbelComposition.profile_integral_abel_composition`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityAbelComposition.profile_integral_abel_composition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Index the nonnegative weights by n, with multiplicity n + 1. The weighted first moment is finite. Bernoulli's inequality bounds the profile at y by y times that moment for y in [0, 1]. After multiplication by y to the power −3/2, the bound has the integrable power −1/2.

On positive u, the substitution y = r/(1 + u²) maps onto (0, r). The absolute derivative and the square-root kernel cancel the variable factors. Reflection gives the full-line integral. Its quotient by r is the first Abel transform, so one more Abel integration gives π times the integrated weighted profile at each depth 0 < z ≤ 1.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityAbelComposition.profile_integral_abel_composition`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityAbelComposition.transform_transform`
