# Dual Theta Remainder

## Abstract

Below-cutoff theta–Mellin remainder for prime twists

**Definition 1.1 (Dyadic block of quadratic prime twists).**

Lean statement: `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DualThetaRemainder.thetaTwistPrimeBlock`

*Formalization.* `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DualThetaRemainder.thetaTwistPrimeBlock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural numbers f and X, the block consists of the primes d with X < d ≤ 2X, d ≡ 7 mod 8, and gcd(f, d) = 1.

**Theorem 1.2 (Squared moment of the below-cutoff remainder).**

Lean statement: `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DualThetaRemainder.sum_sq_quadTwist_gaussianTheta_below_div_le`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DualThetaRemainder.sum_sq_quadTwist_gaussianTheta_below_div_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive natural number f, a primitive complex Dirichlet character ψ modulo f, and j ∈ {0, 1} with ψ(−1) = −(−1)^j. For a > 0 and real b, there is a single C > 0 for all positive natural numbers X and all complex s with 1/2 + a ≤ Re(s) ≤ b.

Set T = √(2fX) and write θ_d(t) for gaussianTheta of parity j and coefficients given by quadTwist ψ d. Integrate t^(s−1) θ_d(t) over 0 < t < 1/T to obtain R_d(s). Sum |R_d(s)|² over the dyadic prime block and divide by X. The result is at most C X^(−3a/4). R_d(s) is the raw integral, before any division by the Gaussian Mellin factor.

Write σ = Re(s) and q = fd. Primitivity and the parity of the twist give the theta inversion in norm. Substitution v = 1/(qt) bounds |R_d(s)| by q^(1/2−σ) times the integral of |θ_d(v)| v^(−σ) over v > T/q. Since q ≤ T², this integral is bounded by the tail from 1/T.

Apply scalar Cauchy–Schwarz with factors v^(−(1+a)/2) and v^((1+a)/2−σ) |θ_d(v)|. The first squared integral is T^a/a. Quadratic reciprocity identifies the twist coefficients with ψ(n) J(−d | n) for positive n. Extend the nonnegative sum to 0 < d ≤ 2X and apply the Jacobi Gaussian second moment with η = a/4 to the second squared integral. This bounds the scalar tail moment by a constant times T^(2σ+2η+1).

The factor from inversion after squaring is at most (fX)^(1−2σ). Using T² = 2fX and dividing by X leaves the power X^(1/2−σ+η), bounded by X^(−3a/4). The upper strip bound b controls the factor 2^(σ+η+1/2). [Source derivation](https://github.com/the-omega-institute/trureturing-requests/issues/764#issuecomment-7251865091)

## References

- Truth anchor: `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DualThetaRemainder.sum_sq_quadTwist_gaussianTheta_below_div_le`
- Truth anchor: `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DualThetaRemainder.thetaTwistPrimeBlock`
- Dependency: [D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/ZeroFreeTwist](ZeroFreeTwist.md)
