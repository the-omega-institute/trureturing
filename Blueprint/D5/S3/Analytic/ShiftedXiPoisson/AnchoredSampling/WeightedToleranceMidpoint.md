# Uniform remainder at finite scale

## Abstract

Midpoint correction for the weighted anchor-share gain

**Theorem 1.1 (The midpoint of the two shares determines the bounded correction).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceMidpoint.weighted_anchor_share_gain_midpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceMidpoint.weighted_anchor_share_gain_midpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take q, γ > 0, 0 < t ≤ 1 and 0 ≤ p₁ < p₂ ≤ 1. At share pᵢ let mᵢ be the attained minimum on 0 < x < y ≤ 1 with tolerances (qpᵢ, q(1 − pᵢ), γ) at scale t. Put G = (m₁ − m₂)/(q(p₂ − p₁)), η = (q/γ)^(1/3), O = (1 + √(1 − t))/2, A = O − t/4, u = (2/O)^(1/3), J = (8 − 2t)t/4 and p̄ = (p₁ + p₂)/2. For η ≤ 1/32, the absolute error after subtracting J/(uη) + (8 − 2t)O + 2tA + J(3 + (1 + p̄)t/4)/6 from G is at most 392η.

The second-order expansion at every attained optimum gives y = 1 and a uniform positive lower bound for x/(uη). The reciprocal identity converts the depth remainder to an order-η discount error. The discount center is affine in the share. Testing each optimizer at the other share bounds the difference of minima on every subinterval. The quadratic primitive exactly accounts for the affine term. Repeated bisection sums the local bounds and removes the quadratic error before normalizing by the positive share gap. The estimate includes t = 1 and arbitrarily small positive gaps.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceMidpoint.weighted_anchor_share_gain_midpoint`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover](WeightedToleranceCrossover.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceNearSharp](WeightedToleranceNearSharp.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain](WeightedToleranceSharpGain.md)
