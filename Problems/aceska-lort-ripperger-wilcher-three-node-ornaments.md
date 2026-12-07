---
slug: aceska-lort-ripperger-wilcher-three-node-ornaments
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.threeNode_minimum_lengths
---

# Least cycle lengths for three-node ornaments

## Problem

Question 1.10 of Aceska, Lort, Ripperger and Wilcher asks:

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $s=3$ and $p\in\{1,2,3\}$. The ornament consists of $p$ disjoint
directed cycles of common length $L\ge3$. Definition 1.5 uses the unshifted
weighted sum in Definition 1.4. For a base graph of order $n$, the cycle
labels use $n+1,\ldots,n+pL$ once each. Feasibility asks for such a labeling
and a base DDMOG for which the weighted sum is DDM and uses three attachment
nodes. [Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) · [Issue #39994](https://github.com/the-omega-institute/trureturing/issues/39994)

## Motivation

The number of vertices alone gives an obstruction to short cycle lengths.
The signed sums forced by the weighted join impose further restrictions,
including cases in which the total vertex count reaches that obstruction.

## Gap

Theorem 2.1 gives length six for two cycles. Corollary 2.3 gives the exact
length three for four cycles. The source and companion-data screen in
issue #39994 found no earlier exact minima for one, two or three cycles.
[Preprint](https://arxiv.org/html/2611.10196v1) · [Literature readings](https://github.com/the-omega-institute/trureturing/issues/39994#issuecomment-7424130896)

## Route

The weight of a cycle vertex is its predecessor's offset minus its
successor's offset. The base label to which it attaches is the magnitude of
that difference. At each active magnitude, sum the shifted labels on the
two sides. The base weight is preserved exactly when those sums agree.
Use the sizes and signed differences of the three groups to reduce a
candidate with at most eleven vertices to the remaining length-eleven
case, then exclude that case by finite search.

## Falsifier

Any feasible labeling with one cycle of length at most eleven, two cycles
of common length at most five or three triangles would contradict the
claimed minima. The lower bound requires that the finite search retains
every length-eleven labeling surviving the arithmetic reduction.

## Evidence

For the three upper bounds, respectively, use the following cycles of
offsets above the base order, with the last offset followed by the first.

- One cycle: $(1,2,3,5,8,10,11,12,6,9,4,7)$.
- Two cycles: $(1,3,5,6,4,2)$ and $(7,8,10,12,11,9)$.
- Three cycles: $(1,3,2,4)$, $(5,10,7,12)$ and $(8,6,11,9)$.

Each active magnitude has two vertices of each sign. The common offset
sum is thirteen at every active magnitude in the first two witnesses.
In the last witness, the common sums for magnitudes one, two and three
are five, seventeen and seventeen, respectively.

## Triage

Proved for the unshifted weighted sum and exactly three attachment nodes.
The minimum common cycle length is twelve for one cycle, six for two
cycles and four for three cycles. The exclusions at length three also
show that at least four triangles are needed, and the paper supplies four.
Further cycle counts and attachment counts in Question 1.10 remain open here.

## ASSUMED-UNVERIFIED

Priority beyond the checked sources is unverified.
