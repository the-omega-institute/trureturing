---
slug: haslegrave-2023-bipartite-index-gap
bibkey: haslegrave2023sumindex
doi: 10.1007/s00373-023-02624-0
url: https://arxiv.org/abs/2104.06959v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.exists_bipartite_tree_gap_gt
---

# Haslegrave's bipartite index gap

## Problem

John Haslegrave asks in arXiv:2104.06959v3, Section 5, printed page 9, Question 5.1.

> If G is bipartite, can dif(G) − ⌈sum(G)/2⌉ be arbitrarily large?

The graph is finite and simple. Each index independently minimizes the number of
distinct edge values over all injective integer vertex labelings. For the sum
index the values are endpoint sums. For the difference index they are absolute
endpoint differences. [Versioned paper](https://arxiv.org/pdf/2104.06959v3#page=9)

## Motivation

The reported tree with gap one establishes strictness of the bipartite lower
bound at a single graph. Question 5.1 asks for witnesses above every bound.
[Issue #37448](https://github.com/the-omega-institute/trureturing/issues/37448)

## Gap

At preregistration, the versioned source supplied the open question. Harrington
et al. give the bipartite bound in Theorem 3.3 and the rectangular-grid results
in Theorems 3.15–3.16. Desai and Wang's arXiv:2410.16494v2
studies the sum index and related edge-count questions. The available studies
do not establish priority for either the unbounded tree family or the exact
pair classification. Access to two later difference-index studies was partial.
[Harrington et al.](https://arxiv.org/abs/2008.09265v2) ·
[Desai and Wang](https://arxiv.org/abs/2410.16494v2) ·
[Graph operations follow-up](https://doi.org/10.1142/S0219265926500118)

## Route

Take two copies of the grid [0,r]^k. Join matched points and join the second
copy of each nonzero point to the first copy of its parent, obtained by
decrementing its first positive coordinate. Attach ℓ extra leaves at the root.
The resulting tree has 2(r+1)^k+ℓ vertices within 2kr of the root when k,r>0.
For r≥(4k+1)^(k−1) and ℓ<k, the root degree and two positional labelings give
sum index k+1+ℓ and difference index at most k. A labeling with at most k−1
differences would give at most (4kr+1)^(k−1) distinct signed root-walk count
vectors. That count is smaller than the number of vertices.

Taking k=2g+1 and ℓ=0 gives gap g. Increasing r gives strictly increasing
orders at the same gap. Taking ℓ=m−k−1 realizes each pair (m,k) with
k+1≤m≤2k. The singleton and the single edge realize (0,0) and (1,1).

For necessity, a sign change after translating the labels gives m≤2k.
When m≥2, shift a sum-minimizing set of edge sums and divide by its positive
gcd. The primitive normalized set contains zero and an odd shift t. Within
each connected component, quotients of reflected vertex labels give
same-side injectivity. Parity separates the two sides, and translations
separate components. The resulting differences are |2z−t| for normalized
shifts z. Both 0 and t give the same value, so k≤m−1. Sum indices zero and
one give the edgeless and nonempty matching cases.

## Falsifier

A violation of either exact index for one of the prescribed trees, a repeated
order at different sides in the fixed-gap family, or a finite bipartite graph
with a pair outside the claimed spectrum would falsify the corresponding
statement.

## Evidence

The strict theorem quantifies over all natural lower bounds and chooses gap
one larger. The sign-change bound implies the ceiling is at most the
difference index, so the natural subtraction agrees with signed subtraction.
Every integer lower bound is covered by a nonnegative one. The pair
classification quantifies over all finite bipartite carrier types and does
not impose connectedness. Every pair it allows has a connected acyclic witness.

## Triage

The statements include unbounded gap on trees, infinitely many pairwise
nonisomorphic trees for each nonnegative gap, and the exact spectrum for both
bipartite graphs and trees.

## ASSUMED-UNVERIFIED

Publication priority remains unresolved for the unbounded bipartite gap and
the complete bipartite pair classification.
