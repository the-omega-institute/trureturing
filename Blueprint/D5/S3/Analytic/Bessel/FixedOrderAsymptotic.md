# Large-argument asymptotic of the modified Bessel integral

## Abstract

The fixed real order modified Bessel integral has its Gaussian leading coefficient at positive infinity.

**Theorem 1.1 (Gaussian leading coefficient for every fixed real order).**

Lean statement: `D5/S3/Analytic/Bessel/FixedOrderAsymptotic.fixed_order_besselK_leading`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Bessel/FixedOrderAsymptotic.fixed_order_besselK_leading` (`✓ std3`). ∎

*Citation.* NIST Digital Library of Mathematical Functions (2026). *Modified Bessel functions, integral representations*. DOI: [10.18434/T4J30S](https://doi.org/10.18434/T4J30S). URL: <https://dlmf.nist.gov/10.32.E9>.

*Commentary.*

Fix any real order ν. As the real argument z tends to positive infinity, √z exp(z) Kν(z) tends to √(π/2). Here Kν uses the integral of exp(−z cosh(t)) cosh(νt) over positive t. This is the leading term of DLMF 10.40.2 on the positive real axis.

Substituting t = y/√z and factoring out exp(−z) gives a rescaled integrand. The identity cosh(t)−1 = 2 sinh(t/2)² and the derivative of sinh at zero give pointwise convergence to exp(−y²/2). For z ≥ 1 and y > 0, cosh(t) ≥ 1+t²/2 and |ν|y ≤ y²/4+ν² give the integrable bound exp(ν²) exp(−y²/4). Dominated convergence reduces the limit to the half-line Gaussian integral. The order remains fixed throughout the limit.

## References

- Truth anchor: `D5/S3/Analytic/Bessel/FixedOrderAsymptotic.fixed_order_besselK_leading`
- Dependency: [D5/S3/Analytic/GammaGammaNBU/Result](../GammaGammaNBU/Result.md)
- Dependency: [D5/S3/TotalVariation/Asymptotics/GaussianCoshKernel](../../TotalVariation/Asymptotics/GaussianCoshKernel.md)
