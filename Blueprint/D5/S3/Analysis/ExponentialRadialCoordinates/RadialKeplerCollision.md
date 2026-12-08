# Remaining time for radial Kepler fall

## Abstract

Remaining time for radial Kepler fall

**Theorem 1.1 (Eliminating the closed cycloidal parameter).**

Lean statement: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.cycloidal_remainingTime`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.cycloidal_remainingTime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zachary Slepian; Oliver H. E. Philcox (2021). *A Uniform Spherical Goat (Problem): Explicit Solution for Homologous Collapse's Radial Evolution in Time*. URL: <https://arxiv.org/abs/2103.09823v2>.

*Commentary.*

In Quantum Geometry §24.6, ρ = r/r₀ and s = t/tff. The Lean radius and time have the same dimensionless functions after division by 2M and by cycloidalTime M π, respectively, for M > 0. Equation (2) of Slepian and Philcox uses the half-angle η/2. On 0 ≤ η ≤ π, arcsin √ρ is the complementary half-angle (π−η)/2 and √(ρ(1−ρ)) = (sin η)/2. Thus the remaining time fraction τ = 1−s is (2/π)(arcsin √ρ−√(ρ(1−ρ))). This includes release at η = 0 and collision at η = π.

**Theorem 1.2 (The weighted central-binomial series).**

Lean statement: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.normalizedProfile_hasSum`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.normalizedProfile_hasSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Divide the remaining time at positive radius by ρ√ρ and assign coefficient a₀ at collision. The result has absolutely convergent series Σ aₙρⁿ on 0 ≤ ρ ≤ 1, with aₙ = 4bₙ/[π(2n+3)] and bₙ = choose(2n,n)/4ⁿ. The derivative of half the arcsine difference at x = √ρ is x²/√(1−x²). Integrate the existing binomial kernel termwise on compact intervals below x = 1. The recurrence for bₙ bounds aₙ by (4/π)(bₙ−bₙ₊₁), so telescoping gives uniform absolute convergence up to release.

**Theorem 1.3 (Continuous and strictly increasing normalized tails).**

Lean statement: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.normalizedTail_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.normalizedTail_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural N, subtract the terms of degree below N and divide the error by ρᴺ at positive radius. The shifted series Σ a_(N+k)ρᵏ, extends this quotient continuously to collision. All its coefficients are positive, and the degree-one term gives strict increase on the full closed interval. The endpoint values are a_N at collision and 1−P_N(1) at release.

**Theorem 1.4 (Optimal constants at every truncation order).**

Lean statement: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.sharp_remainder_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.sharp_remainder_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The uniform error lies between Lρᴺ and Uρᴺ exactly when L ≤ a_N and U ≥ 1−P_N(1). The lower constant follows from the collision limit of the normalized tail, and the upper constant is attained at release. For the optimal constants both inequalities are strict at interior radii. At collision the unnormalized error is zero for N > 0, while for N = 0 the lower bound is attained and the upper bound is strict.

**Theorem 1.5 (The direct collision exponent estimate).**

Lean statement: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.remainingTime_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.remainingTime_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At N = 0 the optimal constants give (4/(3π))ρ√ρ ≤ τ ≤ ρ√ρ. The ratio τ/(ρ√ρ) tends to 4/(3π) at collision and equals one at release. The time and both sides vanish at collision.

## References

- Truth anchor: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.cycloidal_remainingTime`
- Truth anchor: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.normalizedProfile_hasSum`
- Truth anchor: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.normalizedTail_spec`
- Truth anchor: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.remainingTime_bounds`
- Truth anchor: `D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.sharp_remainder_bounds`
- Dependency: [D5/S3/Analytic/OriginalHalfBinomialIntegral](../../Analytic/OriginalHalfBinomialIntegral.md)
