# Compact Theta Coefficients at Primes at Least Five

## Abstract

The compact theta coefficient estimate at primes at least five.

**Theorem 1.1 (The derivative estimate at inert exponent two).**

Lean statement: `D5/S3/Zeros/GRH/New/Curve/FormalParameterInertCoefficient.norm_coeff_le_of_deriv_inert_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/Curve/FormalParameterInertCoefficient.norm_coeff_le_of_deriv_inert_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Levent Alpöge with Claude (2026). *The Generalized Riemann Hypothesis for Dirichlet L-functions, in Lean 4 (compact edition)*. URL: <https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md>.

*Commentary.*

Let p ≥ 5 be prime, set Q = p² − 1, and put P = ϖ^Q for a scalar ϖ in ℂ_p with ‖P‖² = p⁻². Let m, n, Z, and μ be formal power series over ℂ_p. Assume every coefficient of n′ and Z′ has norm at most one, the coefficient of Z in degree j + 1 vanishes for every natural j with Q ∤ j, and m′ = nZ′.

Let m̃ consist of the terms of m in degrees congruent to p + 1 modulo Q. Assume μ(X) = (ϖ^(p + 1)/p)⁻¹ m̃(ϖX). The coefficients of μ in degrees p + 1 and p + p² have norm at most one. After subtracting these two terms and dividing by P, every coefficient still has norm at most one.

In degree k = p + 1 + QI, rescaling multiplies the coefficient of m by pPᴵ. A contributing term of m′ in degree k − 1 involves the coefficient of n in degree i = p + Q(I − J), with 0 ≤ J ≤ I. The p-adic valuations of k and i sum to at most I + 1 for I ≤ 1 and at most I for I ≥ 2. For I ≥ 6 this follows by bounding both indices below p^(⌊I/2⌋ + 1). For 2 ≤ I ≤ 5, p does not divide k and the valuation of i is at most I. For I = 0 and I = 1 the valuations follow from k = p + 1 and k = p(p + 1), respectively, and the two possible indices i = p and i = p + Q.

The factor pPᴵ compensates for the derivative factors k and i in each contributing term. For I ≥ 2 it leaves a factor of norm ‖P‖. The ultrametric inequality gives the same bound for the sum, and coefficients outside the designated residue class vanish.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/Curve/FormalParameterInertCoefficient.norm_coeff_le_of_deriv_inert_coefficient`
- Dependency: [D5/S3/Zeros/GRH/Lib/CM/LocalHeight/IsogenyIntegrality](../../Lib/CM/LocalHeight/IsogenyIntegrality.md)
- Dependency: [D5/S3/Zeros/GRH/Lib/General/Algebra/JetChainRule](../../Lib/General/Algebra/JetChainRule.md)
