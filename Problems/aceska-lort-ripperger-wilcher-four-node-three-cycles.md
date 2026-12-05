---
slug: aceska-lort-ripperger-wilcher-four-node-three-cycles
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeThreeCycles.threeCycles_fourNode_minimum
---

# Minimum length for three directed cycles with four attachment nodes

## Problem

Question 1.10 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments*, arXiv:2611.10196v1,
asks

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $p=3$ and $s=4$. The minimum ranges over all finite oriented DDM bases
with their specified consecutive DDM labelings and all common cycle lengths
$L\ge3$. For base order $n$ the three disjoint cycles have labels $n+1$ through
$n+3L$ bijectively. In the weighted sum at shift zero, both original arc sets
and labelings are retained. The combined labeling must be DDM and exactly four
distinct base vertices must be incident to the cycles.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) ·
[Preregistration #40124](https://github.com/the-omega-institute/trureturing/issues/40124)

## Motivation

The minimum measures the common cycle length needed for signed label balance
at four distinct base vertices when the ornament has three components.

## Gap

The repository determines the two-cycle case at four attachments. Corollary 2.9
of the preprint determines the four-cycle case at four attachments. The
preregistration's preprint and repository search found no earlier exact
settlement for three cycles with four attachment nodes.
[Two-cycle case](https://github.com/the-omega-institute/trureturing/pull/40118) ·
[Corollary 2.9](https://arxiv.org/html/2611.10196v1#S2.Thmtheorem9) ·
[Literature scope](https://github.com/the-omega-institute/trureturing/issues/40124)

## Route

The graph correspondence gives four realized magnitudes of predecessor-minus-
successor weights. All lie in the base label interval, requiring $n\ge4$.
Both signs occur at each magnitude and have equal sums of distinct positive
labels, giving at least three cycle vertices per class. Length three gives
only nine vertices. At length four, the twelve-vertex exclusion
`DDMOGFourNodeOrnaments.twelve_impossible` applies. Its four singleton-side
labels would have to sum to $6n+39$, but their bounds first force $n=4$ and
their distinctness then limits the sum to $61<63$.

## Falsifier

A feasible attachment with $n<4$ or $L<5$, or a labeled oriented DDM base of
order four without a feasible pentagon triple, contradicts the theorem.

## Evidence

The Lean proof uses the cyclic offsets $(1,2,5,4,3)$, $(6,13,7,10,9)$, and
$(8,14,11,12,15)$. After adding four, the actual label sums on both signs are
$17,23,18,32$ at magnitudes $1,2,3,4$, respectively. The proof checks these
equalities and the support locally. The weighted-sum correspondence supplies
the graph attachment and DDM labeling at every labeled oriented base of order
four. With the edgeless base, the join has 30 arcs and weight zero at all 19
vertices, also verified by direct reconstruction from the three rows.

## Triage

The minimum over all finite labeled oriented DDM bases is attained at five.
Every feasible attachment has $n\ge4$ and $L\ge5$. The theorem gives fixed-base
attainment for order four.

## ASSUMED-UNVERIFIED

Priority beyond the preprint and the related sources in the preregistration is
unverified. Fixed-order attainment at orders greater than four is outside the
proved conclusion.
