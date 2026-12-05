---
slug: aceska-lort-ripperger-wilcher-five-node-cycle-counts
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeCycleCounts.fiveNode_minimum_cycle_counts
---

# Minimum cycle counts for five-node ornaments

## Problem

Question 1.9 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments*, arXiv:2611.10196v1,
asks

> Given integers $L\geq 3$ and $s\geq 1$, what is the minimal $p$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $s=5$ and fix $L\in\{3,4,5\}$. A count $p$ is feasible if there is a finite
oriented DDM base of order $n$ with a specified consecutive DDM labeling and a
bijection from the vertices of $p$ disjoint directed $L$-cycles onto
$n+1,\ldots,n+pL$.
The unshifted weighted sum must retain both arc sets and labelings, be oriented
and DDM, and have exactly five distinct base vertices incident to cross arcs.
The minimum ranges over all such bases and labelings.
[Definitions 1.4 and 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Question 1.9](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9) ·
[Issue #40298](https://github.com/the-omega-institute/trureturing/issues/40298)

## Motivation

Available labels must support five distinct attachment magnitudes and balance
the positive and negative internal weights at each magnitude.

## Gap

The preprint's Theorem 1.6 fixes four cycles. The existing five-node results for
Question 1.10 fix the cycle count and give attaining lengths. The lower bound
here must cover every smaller count at each fixed length.
[Preprint](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem6) ·
[Four-cycle case](aceska-lort-ripperger-wilcher-five-node-four-cycles.md) ·
[Five-cycle case](aceska-lort-ripperger-wilcher-five-node-five-cycles.md) ·
[Six or more cycles](aceska-lort-ripperger-wilcher-five-node-six-or-more.md)

## Route

Five balanced classes of distinct positive labels require at least $15$
vertices. At equality each class is a triple, and the five singleton side
labels have sum at most $5n+65$. Balance would give $15n+120\leq10n+130$,
incompatible with $n\geq5$. This excludes five triangles and three pentagons.
Six triangles have total label sum $18n+171$, while balance requires an even
total. For squares, the involution that moves each vertex two positions
reverses its weight. Each class thus has even size at least four, requiring at
least twenty square labels.

## Falsifier

An admissible attachment into any consecutively labeled finite oriented DDM base
with at most six triangles, four squares, or three pentagons would contradict
the corresponding lower bound.

## Evidence

The weighted-sum correspondence extracts the balanced classes from an arbitrary
feasible labeled base and ornament. The existing witnesses attain the bounds on
edgeless bases of orders seven, five, and five respectively.
[Lean theorem](../D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeCycleCounts.lean)

## Triage

The least cycle counts for common lengths three, four and five are respectively
seven, five and four.

## ASSUMED-UNVERIFIED

Priority beyond the versioned preprint and the repository sources cited in
issue #40298 is unverified.
