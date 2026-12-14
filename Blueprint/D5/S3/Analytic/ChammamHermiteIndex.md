# Chammam’s Question 7.2 on the Hermite positivity index

## Abstract

The positivity and positive-definiteness sets of the Hermite Cauchy powers.

Question 7.2 in §7 of Wathek Chammam’s arXiv:2611.33244v1 (HTML anchor S7.Thmtheorem2) asks for the exact Hermite index, whether the positivity set is an interval, and whether every exponent in (0, 2] gives a positive-definite power. Theorem 7.1 gives positive-definiteness at 1 and 2 and an index bound of 5.

**Theorem 1.1 (The Hermite positivity index is two).**

Lean statement: `D5/S3/Analytic/ChammamHermiteIndex.chammam_q7_2`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ChammamHermiteIndex.chammam_q7_2` (`✓ std3`). ∎

*Resolves.* `Problems/chammam-2026-hermite-positivity-index` (proved) by `D5/S3/Analytic/ChammamHermiteIndex.chammam_q7_2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chammam-2026-hermite-positivity-index","declaration_gid":"D5/S3/Analytic/ChammamHermiteIndex.chammam_q7_2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Wathek Chammam (2026). *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*. URL: <https://arxiv.org/pdf/2611.33244v1#page=9>.

*Commentary.*

The normalized Hermite functional H has even moments (2k)!/(4ᵏ k!) and zero odd moments. Real Cauchy powers use exp(s log G(H)), where the ordinary formal series G(H) has raw moments as coefficients. The set of nonnegative exponents with nonnegative values on all squares is [0, 2], so its extended-real supremum is 2. The set of positive exponents with strictly positive values on every nonzero square is (0, 2].

For a normalized functional u let A multiply by X and let P map p to u(p)·1. For 0 ≤ λ ≤ 1 set Dλ = I + (√λ − 1)P. The deformed functional uλ evaluates p as u(p(Dλ A Dλ)1). Symmetry for the bilinear form u(pq) makes uλ nonnegative on squares whenever u is. Its formal moment series is (1 − λK)⁻¹, where K = 1 − G(u)⁻¹. Since K has zero constant term, the degree-n coefficient uses only Kʲ with 0 ≤ j ≤ n. For 0 < r < 1 the normalized Beta(r, 1 − r) average replaces λʲ by the rising factorial (r)ⱼ/j!, giving the Cauchy power uʳ.

Suppose Hˢ is positive for s > 2. Take u = Hˢ and r = 1/s, so uʳ = H. For each 0 < y < 1 and real polynomial k, the sum of squares Q = (1 + X²k)² + (Xyk)² is nonnegative under uλ. A second square completion gives uλ(Q) ≥ 1/2 for 0 ≤ λ ≤ y²/(1 + u(X²)). The Beta mass of this window gives H(Q) ≥ c y^(2r) for a constant c > 0 independent of y and k.

Write h₂ₘ(X) for the probabilists’ Hermite polynomial of degree 2m evaluated at √2 X. Normalize it by h₂ₘ(iy) to obtain q = 1 + (X² + y²)k. The squared norm H(h₂ₘ²) is (2m)!. The first two terms of the even expansion at iy give |h₂ₘ(iy)| ≥ (2m − 1)!!(1 + 2my²). Taking m ≥ max(1, y⁻⁵) gives H(q²) ≤ y. On the real axis Q(x) is the sum of y²/(x² + y²) and x²q(x)²/(x² + y²). The Gaussian expectation of the first term is at most 4y, giving H(Q) ≤ 5y. For sufficiently small y this contradicts the lower bound, since 2r < 1.

At exponent 2 the Cauchy square is the mixture of sign-symmetrized square-root Gamma(2) evaluations with uniform and arcsine parameters. The positive radial density gives strict positivity on nonzero squares. For 0 < s < 2 apply the rank-one Beta mixture to u = H² with r = s/2. At λ = 1 the deformation equals u, so continuity gives a positive contribution on an interval inside (0, 1). At exponent zero the functional is evaluation at zero.

## References

- Truth anchor: `D5/S3/Analytic/ChammamHermiteIndex.chammam_q7_2`
- Dependency: [D5/S3/Analytic/ChammamCauchyPositivity](ChammamCauchyPositivity.md)
- Dependency: [D5/S3/Analytic/KummerRatio/BetaIntegral](KummerRatio/BetaIntegral.md)
