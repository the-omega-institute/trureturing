# Exact finite Legendre pairing

## Abstract

The frozen scaled Legendre kernel has an exact finite integral pairing.

**Theorem 1.1 (Pairing with the terminating polynomial).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/FiniteLegendrePairing.scaledKernel_eq_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/FiniteLegendrePairing.scaledKernel_eq_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive integer n and all real x and y, the frozen scaled kernel is the integral on the unit interval of the product of phi n evaluated at tx and ty. In degree m from 0 through n−1, the coefficient of phi n is (−1)^m divided by (m!)² times the product of 1−i²/n² over i from 1 through m.

The normalized adjacent-mode recurrence telescopes to the Christoffel–Darboux boundary term. Comparing the adjacent polynomial coefficients gives its Wronskian representation. The derivative of this Wronskian is the paired integrand times x−y, and the Wronskian vanishes at zero. Continuity gives the diagonal from the distinct-argument identity. The formula also includes zero arguments and n = 1.

The finite identity supplies the kernel representation for Appendix H in both English and Chinese, with the spatial normalization used in Books #10463 and formalization request #2093.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/FiniteLegendrePairing.scaledKernel_eq_integral`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre](ScaledLegendre.md)
- Dependency: [D5/S3/Analytic/LegendreCenteredMultiplication](../../LegendreCenteredMultiplication.md)
