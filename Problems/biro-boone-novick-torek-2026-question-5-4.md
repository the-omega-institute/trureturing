---
slug: biro-boone-novick-torek-2026-question-5-4
bibkey: biro2026infinitemetric
doi: 10.48550/arXiv.2604.14405
url: https://arxiv.org/abs/2604.14405v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/WellCoveredPowerCliqueProduct.distance_certificate
---

# Biró–Boone–Novick–Torek Question 5.4

## Problem

> Let G be a graph. Is it true that if for all finite W ∈ V(G), there
> is no bad pair in G_W, then β_S(G) < ∞?

[arXiv:2604.14405v2, §5, p. 10](https://arxiv.org/pdf/2604.14405v2#page=10).
Definition 5.1 treats W as a subset of vertices. Section 1.1 restricts the
graph to be connected and locally finite. Each finite W, including the empty
set, must permit a direction-compatible path between every distinct pair
in at least one direction. The conclusion asserts existence of a finite
strong resolving set.

## Motivation

Section 5 proposes mixed orientations derived from geodesic rays as a means
of understanding finite strong dimension. The question asks whether
comparability by such paths is sufficient for finite strong dimension.
The frozen graph distance certificate cited above turns local edge bounds
and steps toward each target into an exact metric for the witness.

## Gap

A direction-compatible path can use undirected edges and need not be
geodesic. Consequently comparability need not supply a shortest path
through either vertex of an unresolved pair. The source does not settle
this issue in §5. [Preregistration #45730](https://github.com/the-omega-institute/trureturing/issues/45730)

## Route

The Nyx candidate in issue #45730 uses the countably infinite graph with vertices x_i,y_i for all i ≥ 0
and edges x_i x_(i+1), x_i y_i, y_i x_(i+1).
Represent x_i by 2i and y_i by 2i+1. The alternating sequence of labels
is an ordinary spanning ray with shortcuts between successive even labels.
Each vertex has finite degree (at most four).

For natural labels a < b, the graph distance is

$$d(a,b)=\lfloor (b+1)/2\rfloor-\lfloor a/2\rfloor.$$

Extend the formula by symmetry and zero on the diagonal. It vanishes
exactly on the diagonal, obeys the unit edge bound, and decreases by one
along a step toward any target at positive distance. The frozen distance
certificate gives connectedness and the graph-distance formula. Every
step of a geodesic ray increases the label. Indeed any decreasing step
would contradict the required decrease of one in distance to a
sufficiently large later vertex. Each finite increasing interval is
therefore passable in every mixed orientation.

For any finite S choose n at least the labels of all members. Then
y_n and x_(n+1) are distinct and have identical distances to all
members of S. Equal distances cannot strongly resolve a distinct pair.

## Falsifier

The construction would fail if a geodesic ray could force a successive
edge backwards, if the interval paths failed the directed-edge rule, or
if a finite landmark set could strongly resolve every pair. The distance
formula excludes each condition.

## Evidence

The theorem `D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.result` is the negation of the proposition
`D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.claim`. The witness uses the vertex set ℕ and supplies compatible
paths for every finite W, including the empty set. The equal-distance pair
for each finite S also defeats weak resolution.

## Triage

The triangle chain has infinitely many cycles and lies outside the
finicyclic domain of Corollary 4.11. The result addresses Question 5.4.
Question 5.3 concerns a different implication.

## ASSUMED-UNVERIFIED

The bounded literature and duplication screen in issue #45730 found
no prior settlement of the exact question. Comprehensive published priority
and remote-branch coverage remain unverified.
