---
slug: aires-kahn-2025-order-polytope-variance
bibkey: aireskahn2025balancingextensions
doi: 10.48550/arXiv.2509.11549
url: https://arxiv.org/html/2509.11549v1#S12.E66
triage: theorem
motivation_gids:
  - D5/S3/Arith/AbsoluteValues/Heights/PrekopaLeindler.hasPrekopaLeindler_euclideanSpace
---

# Aires–Kahn Conjecture 12.8

## Problem

Let $P$ be a finite poset and let $x\in P$. Sample $F$ from normalized
Lebesgue measure on the full order polytope of $P$ in $[0,1]^P$. Write
$H(x)=\mathbb E[F(x)]$ and $\operatorname{Win}(x)=\mathbb E[R-Q]$, where
$Q$ is the maximum strict predecessor coordinate with default $0$, and
$R$ is the minimum strict successor coordinate with default $1$.
Conjecture 12.8 asserts

$$
\operatorname{Var}(F(x))\leq
\frac{\operatorname{Win}(x)H(x)(1-H(x))}{2+\operatorname{Win}(x)}
$$

for every such $P$ and $x$. [Equation (66)](https://arxiv.org/html/2509.11549v1#S12.E66)

## Motivation

The bound relates the variance of the marked coordinate to the mean size
of its legal insertion window. In the paragraph before Conjecture 12.8,
Aires and Kahn state the bound for series-parallel posets without giving
a proof in the cited version. They also give a sufficient condition for
equality. For a minimal marked element, $Q=0$ and the conditional law of
$F(x)$ given the other coordinates is uniform on $[0,R]$. Thus
$H(x)=\operatorname{Win}(x)/2$ by equation (21). Substitution in (66) gives
the displayed minimal-element bound, using equation (21) to resolve the
reversed identity in the aside after (66).
[Series-parallel and equality statements](https://arxiv.org/html/2509.11549v1#S12.p16) · [Equation (21)](https://arxiv.org/html/2509.11549v1#S3.E21) · [Aside after (66)](https://arxiv.org/html/2509.11549v1#S12.p17)

## Gap

The insertion window depends on all order constraints, including comparisons
between strict predecessors or successors and elements incomparable with
the mark. The proof needs a uniform estimate for the actual joint law of
the window and the marked coordinate. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/39414)

## Route

Finite FKG on cubical approximations gives opposite monotonicities of the
normalized conditional mean predecessor and successor gaps on interior
slices. A covariance estimate bounds the variance by a multiple of the
second window moment. A logarithmic change of variables and Prékopa–Leindler
give log-concavity of the deletion-window mass in the logarithmic threshold.
Integrating out the mark weights each deletion point by its window length
$R-Q$. The resulting survival comparison and length-biased moment identities
bound the second window moment under the original law.

## Falsifier

A finite poset and marked element for which the variance strictly exceeds
the right-hand side of (66) would refute the conjecture.

## Evidence

The Lean endpoints state the inequality and the equality criterion under
the original normalized order-polytope measure. Both include empty
predecessor and successor blocks through the endpoint defaults.
[Lean source](../D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance.lean) · [Library note](../Library/Convexity/aireskahn2025balancingextensions.md)

## Triage

**Proved.** Equality in (66) holds exactly when no element incomparable
with $x$ is comparable with an element comparable with $x$.
The original events $\{R-Q\ge 1-e^{-s}\}$ shrink as $s$ increases. The
transformed deletion domains grow, and a cross-comparison gives a box
of positive volume in the transformed domain at $s=\log 32$ outside the
domain at $s=\log 2$. The box contributes positive weighted mass, so the
deletion mass divided by the threshold-dependent exponential Jacobian
factor strictly increases between these two values. This makes the second
window moment bound strict and yields strict inequality in (66).

Without cross-comparisons, the three blocks factor on each slice with
$F(x)=t$ and $0<t<1$. Affine transport makes the conditional mean of
$t-Q$ divided by $t$ and the conditional mean of $R-t$ divided by $1-t$
constant in $t$. The slice covariance and deletion-window moment bounds
both attain equality. Together the two cases give the converse to the
source's sufficient equality condition.
[Source equality case](https://arxiv.org/html/2509.11549v1#S12.p16)

## ASSUMED-UNVERIFIED

Historical priority beyond the preregistered literature search remains
unverified. [Literature scope](https://github.com/the-omega-institute/trureturing/issues/39414)
