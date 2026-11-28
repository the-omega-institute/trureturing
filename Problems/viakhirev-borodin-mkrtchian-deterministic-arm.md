---
slug: viakhirev-borodin-mkrtchian-deterministic-arm
bibkey: viakhirevborodinmkrtchian2026winnersbias
doi: 10.48550/arXiv.2610.31948
url: https://arxiv.org/abs/2610.31948v1
triage: theorem
motivation_gids:
  - D5/S3/Estimation/WinnersBiasDeterministicArm.result
---

# A deterministic arm at equality in the independent winner’s bias bound

## Problem

Viakhirev, Borodin and Mkrtchian state the necessity question in §7 and Appendix D.5 of *Sharp Bounds on the Winner’s Bias under Independent and Nonnegatively Correlated Noise*.

> The attainment analysis leaves one open question: whether every attaining configuration in Theorem~3 must contain a deterministic arm is proved at $M = 2$ and conjectured for general $M$ (the conjecture is used nowhere).

| Source clause | Lean counterpart |
| --- | --- |
| General arm count | Every natural $M$ with $2\le M$ and arms indexed by `Fin M`. |
| Independent centered real arms with finite second moments | An arbitrary probability space, with `iIndepFun`, zero integral, and `MemLp` at exponent two for each arm. |
| The expected maximum and total variance | `winnerBias` integrates the pointwise supremum, and `totalVariance` sums the Mathlib variances. |
| Attainment of the sharp ratio | Positive total variance, and `winnerBias P Z = sharpConstant M * Real.sqrt (totalVariance P Z)`. |
| A deterministic arm | An index `i` with `∀ᵐ ω ∂P, Z i ω = 0`, since the arms are centered. |

## Motivation

This is the necessity implication in the equality case of Theorem 3. Its admission basis is `open-problem-resolution` under the preregistration. [#28994](https://github.com/the-omega-institute/trureturing/issues/28994)

## Gap

The literature screen in the preregistration located a proof for two arms in Appendix D.5. The general arm count is the outstanding clause in that source. [Preregistration #28994](https://github.com/the-omega-institute/trureturing/issues/28994)

## Route

Exact finite replacement preserves the objective and each arm’s second moment. On a common finite support containing zero, each centered marginal of positive variance is a mixture of its zero atom and nondegenerate centered two-point laws. The product expectation of the maximum and of the sum of squared coordinates decomposes into the corresponding Bernoulli branch expectations. A branch with a zero component uses one such component as the floor. Further zero components contribute neither to the maximum above the floor nor to the variance.

If all original variances are positive, the product has a positive-weight branch with every component nondegenerate. Binary strictness on that branch and the nonstrict bounds elsewhere give a strict weighted bound. Cauchy–Schwarz passes it to the original total variance. Equality therefore forces one variance to vanish.

## Falsifier

An independent centered square-integrable family of at least two real arms with positive total variance and positive variance in every arm, attaining the Theorem 3 ratio, would refute the claim.

## Evidence

The official Mathlib build checks `D5/S3/Estimation/WinnersBiasDeterministicArm.result` at the literal preregistered type `claim`. The axiom closure is `propext`, `Classical.choice` and `Quot.sound`. To witness simultaneous satisfiability of the premises, take $M=2$ with a fair random sign and a constant zero arm. The total variance is $1$ and both the expected maximum and the sharp bound equal $1/2$.

## Triage

### What the settlement shows

Exact finite replacement transfers a strict inequality back to the original independent laws because it preserves both the objective and each second moment. Every positive-variance centered marginal gives positive mass to nondegenerate two-point components, so their product gives a strictly positive deficit in the weighted bound. Necessity holds for every $M\ge 2$ with positive total variance by `D5/S3/Estimation/WinnersBiasDeterministicArm.result`.

The equality laws of the remaining arms and quantitative stability near equality remain open here. The paper uses the conjecture in no subsequent result.

## ASSUMED-UNVERIFIED

Literature coverage and priority outside the bounded preregistration screen remain unverified. [Preregistration and literature scope](https://github.com/the-omega-institute/trureturing/issues/28994)
