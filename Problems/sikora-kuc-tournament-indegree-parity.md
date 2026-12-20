---
slug: sikora-kuc-tournament-indegree-parity
bibkey: sikorakuc2026parity
doi: 10.48550/arXiv.2612.14000
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.exists_odd_card_equalParitySubsets_gt_mul_pow
---

# Sikora and Kuc’s Question 9.2(c)

## Problem

Witold Sikora and Piotr Kuc ask, “Is the base φ in Corollary 1.2 optimal?” Their corollary bounds the number of vertex sets of an $N$-vertex tournament on which all induced indegrees have the same parity by $2\varphi^N-1$, with the empty set included and $\varphi=(1+\sqrt{5})/2$. [Question 9.2(c)](https://arxiv.org/html/2612.14000v1#S9.I2.ix3.p1.1) · [Corollary 1.2](https://arxiv.org/html/2612.14000v1#S1.Thmtheorem2)

## Motivation

The upper bound identifies a candidate exponential growth rate for the largest such count over tournaments of each order. An explicit family that beats $Cb^N$ for every $0<b<\varphi$ and every fixed real $C$ establishes that no smaller positive base works uniformly.

## Gap

Issue #43832 preregisters this named question from the 2026 v1 preprint. It falls in tier 1. The preregistration reports a bounded literature screen using the authors, title, equal-parity and carousel terms, and related Paley work. [Issue #43832](https://github.com/the-omega-institute/trureturing/issues/43832) · [Versioned source](https://arxiv.org/abs/2612.14000v1)

## Route

On $\operatorname{Fin} N$, orient an edge from the smaller label to the larger when the two labels have equal parity, and from the larger to the smaller otherwise. Take the cumulative sums, including $0$ and $N-1$, of an odd composition of $N-1$. For odd $N\ge3$, the number of sums is odd and the labels alternate in parity. In the sorted set of size $2k+1$, the vertex at zero-based index $i$ has $\lfloor i/2\rfloor$ earlier incoming neighbors and $k-\lfloor i/2\rfloor$ later incoming neighbors. Its indegree is $k$.

Taking consecutive differences recovers the composition. For positive total $m$, the number of odd compositions is $F_m$, from the split between an initial one and an initial odd part at least three. The induced subsets give the lower bound $F_{N-1}$ at odd $N\ge3$. The same inequality at $N=1$ follows from $F_0=0$.

## Falsifier

A uniform bound $Cb^N$ with $0<b<\varphi$ would apply to the explicit parity tournament at every order. The Lean endpoint gives an odd order $N\ge3$ with a strictly larger count for each such $b$ and $C$.

## Evidence

The endpoint gives the Fibonacci bound for every odd $N$. Its primary declaration `EqualIndegreeParity.exists_odd_card_equalParitySubsets_gt_mul_pow` takes real $b,C$ with $0<b<\varphi$ and concludes that some odd $N\ge3$ satisfies $Cb^N$ strictly below the number of counted subsets. Both declarations use the standard axiom set `propext`, `Classical.choice`, `Quot.sound`. The count filters the full powerset by equality of all induced indegree parities.

## Triage

- **Proved.** The explicit tournament gives the lower bound and rules out every smaller positive exponential base.
- **Literature-attested.** Corollary 1.2 supplies the universal upper bound at base $\varphi$. Together the two bounds answer Question 9.2(c) affirmatively. [Corollary 1.2](https://arxiv.org/html/2612.14000v1#S1.Thmtheorem2)
- **Open here.** The exact extremal count and equality cases are outside these bounds.

## ASSUMED-UNVERIFIED

The source-to-Lean correspondence is a mathematical reading of the cited question and corollary. The bounded literature screen establishes the scope checked in the preregistration. Publication priority remains unverified.
