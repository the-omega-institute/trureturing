---
slug: caro-zarb-2026-problem-35
bibkey: carozarb2026spreads
doi: 10.48550/arXiv.2612.16300
url: https://arxiv.org/abs/2612.16300v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/Hall/PrescribedDifferences.numbering_iff_sum_eq_zero
---

# Caro–Zarb Problem 35 on normalized degree spreads

## Problem

Caro and Zarb pose the following question in §6, Problem 35 of arXiv:2612.16300v1.

> Do the limits of $\operatorname{MT}(n,d,k)/n$ and $\operatorname{MD}(n,d,k)/n$ agree for every $(d,k)$?

For each pair of integers $d\ge1$ and $k\ge0$, the two quotients must
have limits and those limits must be equal as the integer order
$n\ge d+1$ tends to infinity. For a finite simple undirected graph, its $k$-spread is
the maximum vertex count in a closed degree window $[a,a+k]$ with
integer $a\ge0$. $\operatorname{MD}$ minimizes this over $n$-vertex
edge-maximal $d$-degenerate graphs. Every nonempty subgraph must contain
a vertex of degree at most $d$, and adding a missing edge on the same
vertices must violate this property. $\operatorname{MT}$ minimizes
over $n$-vertex $d$-trees. These start with $K_d$ and attach each new
vertex to all vertices of one existing $d$-clique.
[Problem 35](https://arxiv.org/html/2612.16300v1#Thmtheorem35) ·
[Definitions in §1](https://arxiv.org/html/2612.16300v1#S1) ·
[$d$-tree definition](https://arxiv.org/html/2612.16300v1#S2.SS2.p4.1)

## Motivation

The question asks whether requiring each set of earlier neighbors to
form a clique changes the leading term of the minimum spread. Theorem 17
gives the $\operatorname{MD}$ limit as $2(th-d)/(ht(t+1))$, where
$h=k+1$ and $t=\max\{1,\lceil 2d/h\rceil\}$. Proposition 34 proves
existence of the $\operatorname{MT}$ limit.
[Theorem 17](https://arxiv.org/html/2612.16300v1#Thmtheorem17) ·
[Proposition 34](https://arxiv.org/html/2612.16300v1#Thmtheorem34)

## Gap

Corollary 32 already gives equality when $d\le4$, $k=0$, or $k\ge d-1$.
The remaining range is $d\ge5$ and $1\le k\le d-2$. The bounded
literature search found no earlier exact settlement in the sources it
covered.
[Corollary 32](https://arxiv.org/html/2612.16300v1#Thmtheorem32) ·
[Literature note](../Library/Analysis/carozarb2026spreads.md#literature-search) ·
[Issue #43542](https://github.com/the-omega-institute/trureturing/issues/43542)

## Route

For $d\ge1$ and $n\ge d+1$, the separate bounds from
`CaroZarb.md_le_mt` and `CaroZarb.mt_le_md_add` together give
$0\le(\operatorname{MT}(n,d,k)-\operatorname{MD}(n,d,k))/n\le(2d-1)/n$.
At fixed $d,k$ the upper bound tends to zero. Applying this to the
published $\operatorname{MD}$ limit gives an affirmative answer and the
common value in Theorem 17 as a mathematical deduction.
[Finite comparison derivation](caro-zarb-2026-uniform-additive-conjecture.md#route) ·
[Theorem 17](https://arxiv.org/html/2612.16300v1#Thmtheorem17)

For positive $d$, the Lean proof glues two minimizing
$d$-trees of orders $d+L$ and $d+R$ along their initial $d$-cliques.
The attachment orders concatenate and the degrees outside the shared
clique stay the same. Each closed degree window gains at most $d$
vertices beyond the sum of the original counts. Hence
$\operatorname{MT}(d+L+R,d,k)\le\operatorname{MT}(d+L,d,k)+\operatorname{MT}(d+R,d,k)+d$.
For $L>0$, set $A_L=\operatorname{MT}(d+L,d,k)+d$ and set $A_0=0$.
The gluing inequality makes $A$ nonnegative and subadditive, so
Fekete's lemma gives convergence of $A_L/L$ as $L\to\infty$.
Multiplying by $L/(d+L)\to1$ and subtracting $d/(d+L)\to0$ gives
convergence with the paper's full-order normalization. The finite
comparison then gives the same limit for $\operatorname{MD}$.
[Proposition 34](https://arxiv.org/html/2612.16300v1#Thmtheorem34)

At $d=0$, the only graph in either class is edgeless, giving both
optima the value $n$. Both normalized sequences are therefore $1$
at every positive order.

## Falsifier

For fixed legal $d,k$, failure of existence or equality would require
either a failure of the convergence argument or a normalized gap bounded
away from zero along arbitrarily large orders. The latter is excluded by
the finite bound. The gluing check must preserve the original degrees
outside the initial clique and charge at most its $d$ vertices per window.

## Evidence

`CaroZarb.exists_normalized_limits` states that for every natural
$d$ and $k$ there is a real $c$ such that both real quotients converge
to $c$ along the natural numbers as $n\to\infty$.
The declaration GID is
`D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.exists_normalized_limits`.
[Lean owner](../D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.lean) ·
[Issue #43542](https://github.com/the-omega-institute/trureturing/issues/43542)

## Triage

Tier 1 external question. The common-limit statement gives existence
and equality for all published parameter pairs and includes $d=0$,
where the common value is $1$. For positive $d$, the value in Theorem 17
also applies to $\operatorname{MT}$ by equality of the limits.

## ASSUMED-UNVERIFIED

Publication priority remains unverified outside the bounded search.
[Literature search](../Library/Analysis/carozarb2026spreads.md#literature-search)
