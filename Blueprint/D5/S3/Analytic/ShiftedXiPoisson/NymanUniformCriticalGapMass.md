# Uniform critical mass for four moving gaps

## Abstract

Uniform finite-cutoff estimate for the integrated critical mass with four moving rates.

**Theorem 1.1 (Weighted error of the critical mass).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanUniformCriticalGapMass.critical_mass_uniform_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanUniformCriticalGapMass.critical_mass_uniform_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix natural numbers m, N and d, a positive depth parameter a, and rates b and v with bv = 1. The depth list depthRates m a is a permutation of d + 1 copies of b and a fixed finite tail strictly below b. Here b is the maximal depth rate and v is the gap scale. The fixed coordinates q satisfy q² < v. Write HD for the product of 1/(1 − t/b) over the depth tail and HG for the product of 1/(1 − q²/v) over the fixed gap coordinates. The gap list contains N + 4 coordinates, with N fixed and four moving squared gaps v times r and the three exponentials at scale 1/k. Fix their three real exponents α, β and γ.

Set n = N + 3 and λ = k(1 − r). Divide the order-k mass by k³ times the binomial coefficient (n + k + 1 + d choose d). The comparison value is the tetrahedral probability average at fourth exponent −λ times b^(n + 1) HD HG / (6 a^m √b). One constant C ≥ 0 bounds the absolute error by C/[k(1 + λ)] for all positive natural k and all r in [0, 1].

The two spectral estimates apply on the same integration variable u > 0, with spectral arguments u² for depth and u⁻² for the gaps. After multiplying each factor by its spectral denominator, the depth stays between zero and HD. The weighted gap coefficient has a uniform upper bound from the geometric sum. The product difference splits into the gap error times the actual depth and the depth error times the gap coefficient.

The critical relation bv = 1 cancels the cutoff-dependent rate powers. The remaining nonnegative kernel is the reciprocal of (1 + bu²)(1 + vu⁻²). Its positive half-line integral with the mass prefactor is 1/√b. The fixed tails can contain repetitions or be empty. The estimate holds at r = 0 and r = 1 and along permitted cutoff-dependent choices of r.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanUniformCriticalGapMass.critical_mass_uniform_bound`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing](NymanCriticalPairing.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail](NymanFiniteScaleTail.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTail](NymanFourthGapFixedTail.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer](NymanFourthGapSpectralTransfer.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections](NymanHigherGapCorrections.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting](NymanThreeGapSplitting.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanUniformDepthDeficit](NymanUniformDepthDeficit.md)
