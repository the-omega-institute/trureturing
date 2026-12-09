---
slug: karp-vishnyakova-2025-open-problem-2
bibkey: karpvishnyakova2025generalized
doi: 10.48550/arXiv.2509.13897
url: https://arxiv.org/html/2509.13897v1
triage: theorem
motivation_gids:
  - D5/S3/Zeros/PochhammerDeformation/LinearFactor.linear_factor_preserves_unit_interval
  - D5/S3/Zeros/PochhammerDeformation/QuadraticInterval.lOp_definition
---

# Karp and Vishnyakova Open Problem 2

## Problem

D. Karp and A. Vishnyakova, arXiv:2509.13897v1, §2.1, [Open Problem 2](https://arxiv.org/html/2509.13897v1#Thmopenproblem2), fix $a>0$ and real polynomials $f,g$ whose numerators in
$$
\sum_{n\ge0}f(n)\frac{(a)_n}{n!}x^n=\frac{\hat w_f(x)}{(1-x)^{\deg f+a}},\qquad
\sum_{n\ge0}g(n)\frac{(a)_n}{n!}x^n=\frac{\hat w_g(x)}{(1-x)^{\deg g+a}}
$$
have only real negative zeros. They ask whether the numerator in
$$
\sum_{n\ge0}f(n)g(n)\frac{(a)_n}{n!}x^n
=\frac{\hat w_{fg}(x)}{(1-x)^{\deg f+\deg g+a}}
$$
“also has only real negative zeros?”

The degree convention applies to nonzero polynomials, including nonzero constants. Zero polynomials have no ordinary finite degree in the source formulas.

| Source clause | Lean correspondence |
|---|---|
| Fixed arbitrary positive real $a$ | a : ℝ, ha : 0 < a |
| Real polynomials of defined degree | f g : ℝ[X], hf : f ≠ 0, hg : g ≠ 0 |
| Rising weight $(a)_n/n!$ | Numerator.weight, binomial_coeff, weightedSeries |
| Three defining generating series | hfSeries, hgSeries, hfgSeries, with arbitrary real polynomial witnesses wf, wg, wfg |
| Product has one rising weight and exponent $a+\deg f+\deg g$ | weightedSeries a (f * g), hfgSeries, natDegree_mul |
| All complex zeros of both inputs are real and strictly negative | hfRoots, hgRoots using Numerator.StrictNegative |
| Product numerator has only real negative zeros | wfg ≠ 0 ∧ StrictNegative wfg |

## Motivation

[Issue #42378](https://github.com/the-omega-institute/trureturing/issues/42378) fixes the two-factor extension of Wagner's theorem. The frozen linear-factor result supplies the motivating special case. The related [Open Problem 1.9](vishnyakova-2026-open-problem-1-9.md) concerns the closed Newton root interval.

## Gap

The inspected v1 explicitly calls this extension open. The preregistration reports exact-problem and identifier searches without a full two-factor settlement in the project. Wagner's classical $a=1$ result (DOI 10.1016/0022-247X(92)90261-B) and the frozen one-linear-factor result are antecedents. The full positive-parameter two-factor result is a settlement of the inspected statement, with novelty bounded to the reported search scope.

## Route

1. Numerator.numerator_series and Numerator.numerator_unique establish existence and uniqueness of the polynomial numerator in the formal series for each positive parameter. The product degree is the sum of the degrees.
2. For $q=L_a(f)$ and $d=\deg f$, the numerator is $\sum_{k=0}^d q_k x^k(1-x)^{d-k}$. Numerator.numerator_one and numerator_ne_zero exclude a zero at one and an identically zero numerator.
3. Numerator.numerator_root_iff transports finite roots by $t=x/(1-x)$ for $x\ne1$. This transport covers degree drops because the Newton endpoint $-1$ has no finite inverse image. Numerator.strictNegative_iff proves equivalence to the closed interval condition on $q$ together with a nonzero numerator at zero.
4. TwoFactor.lOp_mul_preserves_unit_interval proves the closed interval product claim. Numerator.numerator_zero identifies the value at zero with $f(0)$, so the corresponding product value is nonzero. The private openProblem2_of_interval_product applies these facts.
5. Numerator.openProblem2 identifies all three arbitrary witnesses by uniqueness and concludes nonzeroness and strict negativity for wfg.

## Falsifier

A positive $a$ and nonzero real $f,g$ satisfying the exact three series identities and input root predicates with a zero, nonreal or positive output root would refute the claim. Fidelity would fail if the weight were squared in the product, the exponent changed, the strict inequality weakened, a degree drop excluded, or the zero and one evaluations omitted. The endpoint covers the stated formal-series reading, including constants and multiplicities.

## Evidence

The source owner is D5/S3/Zeros/PochhammerDeformation/Numerator.lean, declaration openProblem2. The scoped production report validated the endpoint's source-equivalence registration with an open continuation in `Reg/D5/S3/Zeros/PochhammerDeformation/Numerator.lean`.

## Triage

Theorem, frozen under open-problem-resolution (#42378, Proved). The resolution claim is attached to the owning Numerator Scribe Describe node. Thirteen supporting registrations are pending under #42410. [Golden/Frozen/state/D5/S3/Zeros/PochhammerDeformation/Numerator.lean.json](../Golden/Frozen/state/D5/S3/Zeros/PochhammerDeformation/Numerator.lean.json) · [#42410](https://github.com/the-omega-institute/trureturing/issues/42410)

## ASSUMED-UNVERIFIED

The bounded literature screen is reported in #42378. Worldwide priority, later versions and publications beyond that screen remain unverified.

