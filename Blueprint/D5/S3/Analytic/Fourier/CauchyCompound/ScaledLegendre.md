# Scaled shifted Legendre family

## Abstract

The midpoint coefficients and the finite Gram kernel of the scaled shifted Legendre family.

**Theorem 1.1 (Centered coefficient product).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.coeff_scaled_legendre`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.coeff_scaled_legendre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At degree n the scaling contributes the factor k to the power −2n. The difference of the squares of j + 1/2 and l + 1/2 factors as (j − l)(j + l + 1). For n at most j the two products give the falling and rising factorials and recover the frozen binomial coefficients. For n greater than j the factor at l = j vanishes.

**Theorem 1.2 (Finite evaluation at the hard edge).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.eval_scaled_legendre`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.eval_scaled_legendre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the coefficients through degree j yields the finite series of equation (5) in Books #10399, at every complex evaluation point.

**Theorem 1.3 (Finite kernel with midpoint weights).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.scaled_kernel_eq_midpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.scaled_kernel_eq_midpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two evaluations in each term of equation (4) use the same shifted polynomial. The weight (2j + 1)/k² equals 2qⱼ/k for 0 ≤ j < k.

**Theorem 1.4 (Change of variables in the cut Gram matrix).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.tail_gram_eq_scaled`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.tail_gram_eq_scaled` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinate x = k²(1 − r) takes the tail with cut ratio 1 − h/k² to the interval from 0 to h. The Jacobian contributes 1/k², and the reflected Legendre values give a sign on each matrix index. At h = 0 both interval integrals vanish, so the scaled and unscaled matrices are zero.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.coeff_scaled_legendre`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.eval_scaled_legendre`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.scaled_kernel_eq_midpoint`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.tail_gram_eq_scaled`
- Dependency: [D5/S3/Analytic/PolynomialL2Derivative](../../PolynomialL2Derivative.md)
