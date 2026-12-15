---
slug: khamseh-safareh-2026-problem-9-2-limit-existence
bibkey: khamsehsafareh2026doublestars
doi: 10.48550/arXiv.2612.18292
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.exists_blowup_linear_excess
---

# Khamseh–Safareh Problem 9.2, existence of the balanced limit

## Problem

> Determine $\lim_{a\to\infty}R^{3}_{2}(D(a,a))/a$, if it exists; it lies in $[2,3]$.

Here $a$ tends to infinity over the positive integers. The Ramsey number is
the least order at which every three-coloring of a complete host contains
an ordinary balanced double star whose edges omit a common color.
[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)

## Motivation

The question asks whether one limiting coefficient governs the growth of
the forcing order. The definition permits colors to be unused and permits
extra edges among the vertices of the copy.
[Definition 1.1](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem1)

The frozen `BlowupLowerBound.exists_blowup_linear_excess` gives a fixed
positive excess above the spanning-order coefficient, making the
asymptotic growth rate a separate question.
[Linear-excess dossier](khamseh-safareh-2026-problem-9-2-linear-excess.md)

## Gap

The paper's Lemma 2.2 characterizes copies by degree and common-neighbor
counts. Corollary 3.2 gives the upper bound $3a+2$ for at least three colors
and positive balanced leaf counts. Problem 9.2 asks for the limit.
[Lemma 2.2](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem2) ·
[Corollary 3.2](https://arxiv.org/html/2612.18292v1#S3.Thmtheorem2)

Norin, Sun and Zhao establish convergence for a double-star Ramsey parameter with monochromatic
copies in two colors. The Tier 1 literature screen for three colors with
one omitted color is recorded on the problem issue. Citation coverage is
incomplete. [Issue #44353](https://github.com/the-omega-institute/trureturing/issues/44353) ·
[Norin–Sun–Zhao](https://arxiv.org/abs/1605.03612v1)

## Route

The two available neighbor sets support disjoint sets of $a$ leaves
exactly when each has size at least $a$ and their union has size at least
$2a$. Pruning a dense omitted-color graph gives $R(a)\leq 3a+2$. At the
maximum avoiding order, two different colors with vertices of omitted-color
degree at least $2a+1$ would force disjoint sets of at least $2a+1$
low-degree vertices. Their total would exceed the host order.
A clone coloring of the full avoiding host then gives
$R(q(a+1)-1)\geq q(R(a)-1)+1$ for positive $q$.
[Reviewed scaling argument](https://github.com/the-omega-institute/trureturing/issues/44353#issuecomment-7712695238)

## Falsifier

An avoiding coloring at order $3a+2$, or a forcing order at
$q(R(a)-1)$ for $D(q(a+1)-1,q(a+1)-1)$, would contradict the
corresponding finite bound. Failure of convergence would give a strict
test value below the shifted supremum that the normalized ratios fail
to exceed eventually.

## Evidence

`RamseyLimit.ramsey_ratio_tendsto` proves convergence in the reals to
$\sup_{m\in\mathbb N,\,m\geq 2} A(m)/m$, where $A(m)=R(m-1)-1$ uses
natural subtraction before coercion to the reals. The theorem uses the same
`HasCopy`, `DoubleStarVertices`, and `doubleStar` as the finite blow-up result.
The finite bounds $2a+2\leq R(a)\leq 3a+2$ give the stated interval $[2,3]$
by dividing by positive $a$ and taking limits.

## Triage

The compiled theorem establishes existence and the supremum characterization
for balanced double stars in three colors. The linear-excess subquestion has
a separate frozen answer. The questions for at least four colors and for
unbalanced double stars are outside the scope of this result.
[Linear-excess dossier](khamseh-safareh-2026-problem-9-2-linear-excess.md)

### What the settlement shows

For each fixed $m\geq2$, the clone inequality and monotonicity bound the
shifted ratio at $n$ below by the ratio at $m$ multiplied by
$1-(n\bmod m)/n$. Taking the supremum over the possible fixed $m$ gives
both an upper bound for every shifted ratio and the limit of the
sequence. Returning to the original ratio preserves this limit.
The compiled declaration is
`D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit.ramsey_ratio_tendsto`.

## Bounds on the limit

The frozen `RamseyUpperBound.ramsey_ratio_sup_le_five_halves` gives the
upper bound $5/2$. The compiled `RamseyLowerBound.sixteen_sevenths_le_ramsey_ratio_sup`
gives the lower bound $16/7$ for the same supremum. Together they give
$[16/7,5/2]$. The lower endpoint is pending freeze. The exact numerical
value remains open.
[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)
