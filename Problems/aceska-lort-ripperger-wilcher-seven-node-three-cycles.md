---
slug: aceska-lort-ripperger-wilcher-seven-node-three-cycles
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSevenNodeThreeCycles.threeCycles_sevenNode_minimum
---

# Minimum length for three directed cycles with seven attachment nodes

## Problem

Question 1.10 asks, “Given positive integers $p$ and $s$, what is the
minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node
ornament?” Take $p=3$ and $s=7$. Minimize the common length $L\ge3$ over
all finite oriented DDM bases with specified consecutive labels.
For base order $n$, the ornament uses $n+1,\ldots,n+3L$ once each, and
the unshifted weighted sum must be oriented and DDM with the combined labels.
Exactly seven base vertices meet a cross arc.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10)

## Motivation

Each of the seven attachment labels must balance two sets of distinct
positive ornament labels. The number and sum of available labels both
constrain the shortest cycles.

## Gap

The preprint's constructions for four cycles and the minima for three
cycles with fewer attachment nodes do not give the seven-node minimum.
[Issue #40365](https://github.com/the-omega-institute/trureturing/issues/40365)

## Route

The seven positive magnitudes force $n\ge7$. Each balanced class has
at least three labels, so $3L\ge21$. At $L=7$ each class has exactly
three labels, and its total is twice its singleton-side label. Those
seven labels are distinct, so their sum is at most $7n+126$, the
sum of the seven largest labels. The total $21n+231$ exceeds
$2(7n+126)$ for every $n\ge7$.

## Falsifier

A feasible attachment of common length below eight would contradict
the lower bound. An oriented order-eight or order-nine DDM base with
a specified consecutive labeling that admits no such octagons would
contradict the corresponding attainment clause.

## Evidence

The order-eight cyclic rows use magnitudes $2,\ldots,8$. The order-nine
rows use magnitudes $1,3,4,5,6,7,9$. At each magnitude the two sign sides
have equal label sums. The weighted-sum correspondence applies each
table to every specified labeled oriented DDM base of its order. For
either edgeless base, the join has 24 cycle arcs and 24 cross arcs, and
all joined vertex weights vanish.
[Lean proof](../D5/S3/Combinatorics/EdgeLabeling/DDMOGSevenNodeThreeCycles.lean)

## Triage

The lower bound is eight, and orders eight and nine both attain it.
At length seven the singleton-side sum bound rules out the entire
range $n\ge7$, including the odd orders where $21n+231$ is even.
Attainment at length eight for base order seven remains open.

## ASSUMED-UNVERIFIED

Coverage beyond the versioned preprint and repository search is unverified.
