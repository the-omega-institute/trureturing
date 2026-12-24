# Reflected Bessel Correction Coefficients

## Abstract

Reflection gives a polynomial quotient for every positive-order Legendre hard-edge coefficient.

**Theorem 1.1 (Normalized coefficient of the two square products).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/BesselReflectedCoefficients.correctionAt_eq_signed_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/BesselReflectedCoefficients.correctionAt_eq_signed_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any positive integer order r and nonnegative lengths u and v, the reflected polynomial quotient evaluated at (u,v) equals the coefficient of degree r in the product of the two generating polynomials for the lists 1² through u² and 1² through v², multiplied by (−1)^r and divided by u+v+1.

The Newton recurrence evaluates to the elementary symmetric coefficients on each list. The shifted Bernoulli reflection negates the logarithmic derivative, so the product of the series at u and −u−1 is one. Every positive-order numerator therefore has zero remainder on division by the monic linear factor v+u+1.

This quotient is A_r(u,v) in the polynomial extension of the fixed-order Legendre hard-edge correction. In the finite Legendre pairing of #44317, for fixed u and v and n>max(u,v), the formal coefficient of (n⁻²)^r x^u y^v is c_u c_v A_r(u,v). The degree and leading anti-diagonal of A_r, and the operator rank, inertia and remainder estimates, are downstream statements.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/BesselReflectedCoefficients.correctionAt_eq_signed_coefficient`
