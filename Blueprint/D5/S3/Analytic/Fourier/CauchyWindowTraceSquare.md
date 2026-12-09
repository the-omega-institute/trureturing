# Normalized Cauchy kernel square

## Abstract

The exact second kernel moment of the physical Cauchy probability window.

**Theorem 1.1 (Exact product-window integral).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyWindowTraceSquare.physical_window_kernel_sq_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyWindowTraceSquare.physical_window_kernel_sq_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive half-width A, let nu be physicalMeasure A, namely Lebesgue measure restricted to [-A,A] and scaled by 1/(2*A). Both the integral of 1/(1+((x-y)/2)^2) and the integral of the squared modulus of (1-i*(x-y)/2)^(-1) against nu.prod nu equal 2*arctan(A)/A - log(1+A^2)/A^2.

Fubini and the arctangent primitive give the unnormalized row integral 2*(arctan((x+A)/2)-arctan((x-A)/2)). The affine changes of variable and oddness of arctangent give the square integral as eight times the integral of arctangent from zero to A. Integration by parts evaluates this last integral as A*arctan(A)-log(1+A^2)/2. The two measure factors divide the square integral by 4*A^2. The complex squared norm is the real integrand pointwise.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyWindowTraceSquare.physical_window_kernel_sq_integral`
- Dependency: [D5/S3/Analytic/Fourier/CauchyWindowOperator](CauchyWindowOperator.md)
