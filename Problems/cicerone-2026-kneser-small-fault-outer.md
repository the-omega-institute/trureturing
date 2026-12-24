---
slug: cicerone-2026-kneser-small-fault-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
---

# The outer Kneser visibility maximum below the order cutoff

## Problem

For natural numbers $k,n$ with $k+9\le n\le 2k+5$, the greatest
attainable outer cardinality in the original $K(n,2)$ is $\binom n2-k-7$.
The vertices are the two-element ground subsets, adjacent when disjoint.
Each distinct nonadjacent pair with at least one endpoint selected must
have $k+1$ internally disjoint shortest paths whose internal vertices lie
outside the selection.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

The order inequalities imply $k\ge4$. The previously uncovered part
has $4\le k\le59$. The theorem
`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff.outer_below_cutoff_exact`
already gives the same value for $k\ge60$ on these orders. In the paper,
Theorem 6.8 starts at $n=2k+6$.
[Issue #45075](https://github.com/the-omega-institute/trureturing/issues/45075) · [Earlier result](https://github.com/the-omega-institute/trureturing/pull/45063) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Gap

A distinct nonadjacent pair has union a ground triple. The usable middle
vertices of its original shortest paths are precisely the omitted ground
pairs disjoint from that triple. Each triple containing at least one
selected pair must have at least $k+1$ disjoint omissions.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Route

Every triple constrained by the mutual rule is constrained by the outer
rule. The mutual upper bound therefore applies. Its degree obstruction
for $k+6$ omissions gives a triple spanning at most one omitted edge and
meeting at least six, so a larger selection cannot satisfy the required
disjoint-omission count.

For attainment, omit the $k+7$ consecutive edges of a path on $k+8$
ground points. Every triple meets at most six path edges by the
degree-two bound. The remaining omissions provide $k+1$ usable middle
vertices for each pair covered by the outer rule.

## Falsifier

An outer selection of size $\binom n2-k-6$ would contradict the upper
bound. A ground triple containing a selected pair and leaving fewer
than $k+1$ disjoint omissions would refute the construction.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySmallFault.outer_small_fault_exact`
asserts `IsGreatest` on the attainable cardinalities under
`OuterShortest`. At $k=4$ and $n=13$ the maximum is $67$.

## Triage

Tier 1. The result settles the stated interval of Problem 1 for the
outer predicate.
[Issue #45075](https://github.com/the-omega-institute/trureturing/issues/45075)

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded search recorded for this
interval remains unverified.
[Issue #45075](https://github.com/the-omega-institute/trureturing/issues/45075)
