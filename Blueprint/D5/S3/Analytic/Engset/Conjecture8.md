# Global convexity of the Engset function

## Abstract

The finite limits of the Engset quotient define a convex function on the full nonnegative half-line.

**Definition 1.1 (Raw domain of the quotient).**

Lean statement: `D5/S3/Analytic/Engset/Conjecture8.rawDomain`

*Formalization.* `D5/S3/Analytic/Engset/Conjecture8.rawDomain` (`✓ std3`).

*Citation.* Parsiad Azimzadeh and Tommy Carpenter (2016). *Fast Engset computation*. DOI: [10.1016/j.orl.2016.02.011](https://doi.org/10.1016/j.orl.2016.02.011). URL: <https://arxiv.org/abs/1511.00291v5>.

*Commentary.*

For natural numbers N and m and real alpha, the domain consists of real t where 1 − alpha(1 − t) and the sum S(t) are both nonzero. Here M(t) = alpha/(1 − alpha(1 − t)) and S(t) = sum from r = 0 to m of binom(N − 1,r) M(t)^r.

**Definition 1.2 (Engset quotient).**

Lean statement: `D5/S3/Analytic/Engset/Conjecture8.raw`

*Formalization.* `D5/S3/Analytic/Engset/Conjecture8.raw` (`✓ std3`).

*Citation.* Parsiad Azimzadeh and Tommy Carpenter (2016). *Fast Engset computation*. DOI: [10.1016/j.orl.2016.02.011](https://doi.org/10.1016/j.orl.2016.02.011). URL: <https://arxiv.org/abs/1511.00291v5>.

*Commentary.*

For natural N and m and real alpha and t, the expression is binom(N − 1,m) M(t)^m / S(t). The source interprets it on the raw domain.

**Theorem 1.3 (Conjecture 8).**

Lean statement: `D5/S3/Analytic/Engset/Conjecture8.conjecture8`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Engset/Conjecture8.conjecture8` (`✓ std3`). ∎

*Resolves.* `Problems/azimzadeh-carpenter-2016-engset-convexity` (proved) by `D5/S3/Analytic/Engset/Conjecture8.conjecture8`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"azimzadeh-carpenter-2016-engset-convexity","declaration_gid":"D5/S3/Analytic/Engset/Conjecture8.conjecture8","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Parsiad Azimzadeh and Tommy Carpenter (2016). *Fast Engset computation*. DOI: [10.1016/j.orl.2016.02.011](https://doi.org/10.1016/j.orl.2016.02.011). URL: <https://arxiv.org/abs/1511.00291v5>.

*Commentary.*

For every pair of natural numbers N and m with 0 < m < N and every real alpha > 0, there exists f from the reals to the reals. For each real P ≥ 0 the neighborhood filter at P within the raw domain with P removed is nontrivial, and the quotient tends along it to the finite real value f(P). The function f is convex on [0, ∞).

Set y = t + 1/alpha and C = binom(N − 1,m). Away from t = 1 − 1/alpha, the denominator is M(t)^m H(y), where H(y) is the sum from r = 0 to m of binom(N − 1,r) (y − 1)^(m − r). The binomial theorem gives H(y) = y^m when N = m + 1. When N ≥ m + 2, Pascal's identity gives the coefficients a_k = binom(N − 2 − k,m − k) of y^k for 0 ≤ k ≤ m. Extend the coefficients by zero above m. Both cases give H(y) > 0 for y > 0.

Near each P ≥ 0, every point other than the pole lies in the raw domain and the quotient equals C/H(t + 1/alpha). Removing P yields the ordinary two-sided punctured neighborhood filter. Thus the limit is the continuous polynomial reciprocal, including at P = 0. At the pole the translated argument is 1 and H(1) = C, so the value is 1 whenever the pole lies on the half-line. This includes the endpoint pole at alpha = 1.

The coefficient-ratio method is Azimzadeh and Carpenter's Lemma 11. Karp and Sitnik's Lemma 1 uses the same pairing of unequal indices. Here the polynomials are A = H' and B = (yH)', so AB' − A'B equals 2(H')^2 − HH''. The coefficients are log-concave with interval support. Apply `D5/S3/Analytic/KarpZhangReciprocal/Result.balanced_step` at total index i + j + 1 and left index i to see that a_(i+1) a_j − a_i a_(j+1) ≥ 0 for i < j. In the paired finite sum the term (m − 1,m) is strictly positive at y > 0 because a_m = 1 and a_(m+1) = 0.

The reciprocal extension has positive second derivative throughout P > −1/alpha. Its strict convexity on the closed nonnegative half-line gives the source's convexity conclusion.

## References

- Truth anchor: `D5/S3/Analytic/Engset/Conjecture8.conjecture8`
- Truth anchor: `D5/S3/Analytic/Engset/Conjecture8.raw`
- Truth anchor: `D5/S3/Analytic/Engset/Conjecture8.rawDomain`
- Truth anchor: `D5/S3/Analytic/KarpZhangReciprocal/Result.balanced_step`
- Dependency: [D5/S3/Analytic/KarpZhangReciprocal/Result](../KarpZhangReciprocal/Result.md)
