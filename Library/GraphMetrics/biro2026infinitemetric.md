---
bibkey: biro2026infinitemetric
authors: Csaba Biró, Caroline E. Boone, Beth Novick, and Hazel Torek
year: 2026
title: Infinite graphs with finite metric dimension
doi: 10.48550/arXiv.2604.14405
url: https://arxiv.org/abs/2604.14405v2
claim: Question 5.4 asks whether absence of a bad pair in every finite-start-set orientation implies finite strong metric dimension.
strata_touched:
  - D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation
license: citation-only
triage: anchor
---

# Infinite graphs with finite metric dimension

## Verified locator

[arXiv abstract and metadata for v2](https://arxiv.org/abs/2604.14405v2).
[DOI 10.48550/arXiv.2604.14405](https://doi.org/10.48550/arXiv.2604.14405).
[arXiv:2604.14405v2, §5, p. 10](https://arxiv.org/pdf/2604.14405v2#page=10).
The v2 revision is dated 19 November 2026. The source is distributed under
the arXiv perpetual non-exclusive license.

Question 5.4 asks

> Let G be a graph. Is it true that if for all finite W ∈ V(G), there
> is no bad pair in G_W, then β_S(G) < ∞?

Definition 5.1 on p. 9 uses a vertex subset W ⊆ V(G).
Section 1.1 on pp. 1–2 assumes connectedness and local finiteness and
defines the strong metric dimension as the smallest cardinality of a
strong resolving set. A landmark strongly resolves two distinct vertices
when a shortest path from either vertex to the landmark contains the other.

A geodesic W-ray starts in W and all of its finite segments are shortest
paths. Definition 5.1 directs an edge from u to v if at least one geodesic W-ray
traverses the edge from u to v and every geodesic W-ray containing both
endpoints traverses it from u to v.
It leaves the edge undirected in the other cases. Definition 5.2 defines
a bad pair by the absence of a path in either direction that respects
all directed edges. Undirected edges can be traversed in both directions.
Question 5.4 includes the empty set among its finite W.

Theorem 3.2 and Corollary 3.3 give conditions for infinite strong dimension.
Corollary 4.11 characterizes finite strong dimension for infinite finicyclic
graphs. These results precede the questions in §5.
