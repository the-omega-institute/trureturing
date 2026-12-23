---
slug: aceska-lort-ripperger-wilcher-four-node-five-or-more
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies.fourNode_minimum_lengths_ge_five
---

# Minimum length for four-node ornaments with five or more cycles

## Problem

Question 1.10 of Aceska, Lort, Ripperger and Wilcher asks for the least common
length of $p$ directed cycles forming an $s$-node ornament. Take $s=4$ and
$p\ge5$. The minimum ranges over all finite oriented DDM bases of order $n$
with a specified consecutive DDM labeling and all bijections of the cycle
vertices onto $n+1,\ldots,n+pL$. The unshifted weighted sum must have a DDM
labeling and exactly four distinct base vertices incident to the cycles.
[Definitions 1.4 and 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) ·
[Issue #40159](https://github.com/the-omega-institute/trureturing/issues/40159)

## Motivation

At each attachment magnitude the labels of the vertices with positive and
negative internal weights sum equally. Blocks whose signed counts and signed
offset sums both vanish can be shifted to higher consecutive labels and
appended while preserving these equalities.

## Gap

Corollary 2.9 of the preprint gives length four for four cycles. The preprint
does not classify the minimum for four attachments at five or more cycles.
[Corollary 2.9](https://arxiv.org/html/2611.10196v1#S2.Thmtheorem9)

## Route

The total ornament label sum must be even, which excludes triangles whenever
$p\equiv2\pmod4$ at every base order. At $p=5$, the fifteen offsets are
partitioned into triples with four distinct weight magnitudes. Each triple
has two cyclic directions up to rotation. The balance equation at a
magnitude is affine in the base order and a nonzero signed count determines
its only possible value. The finite check excludes five triangles for every
base order.

The quadrilateral construction starts with four quadrilaterals and appends
single quadrilaterals. The triangle constructions start at $p=7,8,9$ and
append a shift-invariant block of four triangles. The square family and the
triangle family for multiples of four work at each order $n\ge4$. The odd
seeds use $n=7$ for $p\equiv3\pmod4$ and $n=4$ for $p\equiv1\pmod4$.
For each choice of order the graph construction applies to every labeled
oriented DDM base of that order.

## Falsifier

A four-attachment triangle arrangement at $p=5$ or $p\equiv2\pmod4$ would
contradict the exclusion. A failed balance or a missing support magnitude
would invalidate the corresponding attaining construction.

## Evidence

The Lean checker normalizes the rows of an arbitrary labeling equivalence
into an oriented partition, proves that the partition occurs in the
enumeration up to row permutation, and checks the result by kernel reduction.
The attaining rows and the block composition proof give a graph-level witness
on the edgeless base of the chosen order.
[Lean classification](../D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies.lean)

## Triage

For every $p\ge5$ the minimum is four when $p=5$ or $p\equiv2\pmod4$, and
three otherwise.

## ASSUMED-UNVERIFIED

Priority beyond the checked sources is unverified.
