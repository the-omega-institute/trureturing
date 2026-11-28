# Compact Theta Coefficients at Prime Eleven

## Abstract

The compact theta coefficient estimate at prime eleven.

**Theorem 1.1 (The derivative estimate at prime eleven).**

Lean statement: `D5/S3/Zeros/GRH/New/Curve/FormalParameterPrimeEleven.norm_coeff_le_of_deriv_prime_eleven`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/Curve/FormalParameterPrimeEleven.norm_coeff_le_of_deriv_prime_eleven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Levent Alpöge with Claude (2026). *The Generalized Riemann Hypothesis for Dirichlet L-functions, in Lean 4 (compact edition)*. URL: <https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md>.

*Commentary.*

Let ϖ be a scalar in ℂ₁₁ and put P = ϖ¹²⁰. Assume ‖P‖² = 11⁻². Let m, n, Z, and μ be formal power series over ℂ₁₁. Assume n′ and Z′ have integral coefficients. For every natural number j with 120 ∤ j, the coefficient of Z in degree j + 1 is zero. Assume m′ = nZ′.

Let m̃ consist of the terms of m in degrees congruent to 12 modulo 120. Assume μ(X) = (ϖ¹²/11)⁻¹ m̃(ϖX). Writing μₖ for its degree-k coefficient, both ‖μ₁₂‖ and ‖μ₁₃₂‖ are at most one. Every coefficient of P⁻¹(μ − μ₁₂X¹² − μ₁₃₂X¹³²) is integral.

In degree k = 12 + 120I the rescaling multiplies the coefficient of m by 11Pᴵ. A contributing term of m′ in degree k − 1 involves the coefficient of n in degree i = 11 + 120(I − J), where J is an integer between 0 and I. For I ≥ 4, both indices are smaller than 11 raised to ⌊I/2⌋ + 1, so their 11-adic valuations sum to at most I. The degrees for I = 0, 1, 2, 3 are handled by divisibility. The ultrametric inequality transfers the resulting bound from each term to the entire coefficient.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/Curve/FormalParameterPrimeEleven.norm_coeff_le_of_deriv_prime_eleven`
- Dependency: [D5/S3/Zeros/GRH/Lib/CM/LocalHeight/IsogenyIntegrality](../../Lib/CM/LocalHeight/IsogenyIntegrality.md)
- Dependency: [D5/S3/Zeros/GRH/Lib/General/Algebra/JetChainRule](../../Lib/General/Algebra/JetChainRule.md)
