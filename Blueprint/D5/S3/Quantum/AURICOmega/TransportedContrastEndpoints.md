# The form on two reflected differences

## Abstract

When are the two differences in a reflected four-point table jointly nonnegative?

**Theorem 1.1 (An exact criterion on one four-point table).**

Lean statement: `D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.reflected_balanced_nonneg_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.reflected_balanced_nonneg_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a symmetric rational four-by-four table with ones on the diagonal. Index it from zero and assume G₀₃ = G₁₂ and G₁₃ = G₀₂. Write A = 1 − G₀₁, C = 1 − G₂₃, and d = G₀₂ − G₁₂.

The Gram expression on every weight vector (u,−u,v,−v) is nonnegative exactly when A and C are nonnegative and d² ≤ AC. Expanding the expression gives twice Au² + 2duv + Cv², with the factor of two multiplying the whole binary form.

For necessity, test the two coordinate axes and apply the Cauchy–Schwarz inequality for a symmetric positive semidefinite bilinear form. Conversely, when A is positive, multiplying the binary form by A gives (Au + dv)² + (AC − d²)v². When A is zero, the determinant bound forces d = 0, leaving the nonnegative term Cv².

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.reflected_balanced_nonneg_iff`
