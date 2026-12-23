# Dencil's real beta integral

## Abstract

The real Euler beta representation of the second derivative of Dencil's terminating polynomial.

Dencil's arXiv:2612.04540v1, Section 19, sets a = α = 1 + t, N = n − 1, P(z) = ₂F₁(−a, −n; 1 − a − n; z), F = P − 1 and A = −c₁ = an/(n+t). The signed lag is βₖ = −∑ⱼ₌₁ⁿ⁻ᵏ cⱼ cⱼ₊ₖ, and Q(x) = ∑ₖ₌₁ᴺ kβₖUₖ₋₁(x) with Uₖ₋₁(cos θ) = sin(kθ)/sin θ for 0 < θ < π and continuous endpoint values.

**Definition 1.1 (Terminating polynomial).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilBetaIntegral.terminatingPolynomial`

*Formalization.* `D5/S3/Analytic/Polynomial/DencilBetaIntegral.terminatingPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real α and natural n the polynomial is the sum of cⱼ Xʲ from j = 0 to n, where cⱼ = (−α)ⱼ(−n)ⱼ / ((1−α−n)ⱼ j!) uses the ascending Pochhammer symbol.

**Definition 1.2 (Real beta integral).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilBetaIntegral.realBetaIntegral`

*Formalization.* `D5/S3/Analytic/Polynomial/DencilBetaIntegral.realBetaIntegral` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real a and b, B(a,b) is the interval integral from 0 to 1 of v^(a−1)(1−v)^(b−1). The positive parameters in the representation give the convergent Euler integral.

**Theorem 1.3 (Euler integral for the second derivative).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilBetaIntegral.eval_secondDerivative_neg_eq_betaIntegral`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilBetaIntegral.eval_secondDerivative_neg_eq_betaIntegral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural m, every real t with 0 < t < 1 and every real R, put n = m+2, N = m+1 and d = N/(N+t). The value P″(−R) is Atd/B(1−t,N+t) times the integral from 0 to 1 of v^(−t)(1−v)^t[1−(1+R)v]^m. Expanding the finite power in −R gives the moments B(1−t+j,N+t−j) for 0 ≤ j ≤ m. The Mathlib beta recurrence and the binomial coefficient recurrence give the same ratios as the differentiated Pochhammer coefficients. At R = 0 the integral is B(1−t,N+t) and P″(0) = Atd.

**Theorem 1.4 (Split at the zero of the linear factor).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilBetaIntegral.eval_secondDerivative_neg_eq_betaSplit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilBetaIntegral.eval_secondDerivative_neg_eq_betaSplit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd m and real R > 0 under the same conditions, put C = Atd/B(1−t,N+t). Then P″(−R) = C/(1+R) times the difference of two terms. The first is the integral from 0 to 1 of y^(m+t)(1−y)^(−t)(1+R/y)^t. The second is R^(m+1+t) times the integral from 0 to 1 of z^m(1−z)^t(1+Rz)^(−t). Splitting the original integral at 1/(1+R) and rescaling the two intervals gives the common factor and the extra power of R.

Equation (20.2) uses these integrals divided by their beta masses B(N+t,1−t) and B(N,1+t). The ratio of the masses is ρ = B(N,1+t)/B(N+t,1−t). To continue the split to Re r > 0, use principal powers. On a small closed disk inside that half-plane, the first kernel and its r derivative are bounded by a constant times 1+y^(−t), while the second kernel and its derivative are bounded. The beta weights make these bounds integrable. Differentiation under the integral and the identity theorem then transport the real equality to the half-plane. Dominated convergence along the positive real axis gives the continuous value at zero.

The Lean identities cover the real integral and split. The continuation, the estimates in Section 20 for t ≤ 1/4 and u ≤ u₀, and the large-degree endpoint comparison require separate proofs. Theorem 23.1 of the paper gives the endpoint comparison at the unique threshold. Conjecture 24.1 asks for the comparison on all of [−1,1] at every odd degree n ≥ 3 and 1 < α ≤ 2.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilBetaIntegral.eval_secondDerivative_neg_eq_betaIntegral`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilBetaIntegral.eval_secondDerivative_neg_eq_betaSplit`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilBetaIntegral.realBetaIntegral`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilBetaIntegral.terminatingPolynomial`
- Dependency: [D5/S3/Analytic/Polynomial/DencilLagAbel](DencilLagAbel.md)
