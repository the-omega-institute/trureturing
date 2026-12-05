---
slug: aceska-lort-ripperger-wilcher-three-node-four-or-more
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification.threeNode_minimum_lengths_ge_four
---

# Minimum length for three-node ornaments with four or more cycles

## Problem

Question 1.10 of Aceska, Lort, Ripperger and Wilcher asks:

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Use $s=3$, $p\ge4$ and the unshifted weighted sum of Definitions 1.4 and 1.5.
Feasibility ranges over all base orders with consecutive labels on the base
and a bijection of the directed-cycle vertices onto the consecutive new labels.
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) · [Issue #40002](https://github.com/the-omega-institute/trureturing/issues/40002)

## Motivation

Blocks with zero signed counts can be shifted to larger labels while
preserving their contribution to each attachment node. This gives infinite
families from a finite set of exact constructions.

## Gap

Corollary 2.3 gives length three for four cycles. The exact values for at
least five cycles are not given in the checked preprint or its companion data.
[Preprint](https://arxiv.org/html/2611.10196v1) · [Issue #40002](https://github.com/the-omega-institute/trureturing/issues/40002)

## Route

A new block appended after an existing block has the same internal weights.
The shift adds a constant times its signed count to each signed sum. Both
quantities vanish for the four-triangle block, so copies extend the triangle
seeds at four, seven and nine cycles. Two- and three-quadrilateral blocks
combine to give all counts at least five.

Every admissible labeling has even total label sum. For length three and
$p\equiv2\pmod4$ the sum is odd. A finite completeness proof checks five
triangles over every possible base order and every three-element set of
weight magnitudes.

## Falsifier

A feasible five-triangle labeling, or a triangular labeling when
$p\equiv2\pmod4$, would contradict the lower bound. An invalid shifted
construction would invalidate the corresponding attainment argument.

## Evidence

The choice of cyclic offsets and the composition argument are recorded in
the formal proof. The five-triangle checker proves its coverage of the
admissible offset partitions and their possible orientations before it
checks the signed sums by kernel reduction.

## Triage

The least common length for $p\ge4$ is three if $4$ divides $p$ or $p$ is
odd and at least seven. It is four in the remaining cases. The cases
$p=1,2,3$ have minima twelve, six and four. Together these results settle
the three-attachment-node case of Question 1.10. Other attachment counts
remain open here.

## ASSUMED-UNVERIFIED

Priority beyond the checked sources is unverified.
