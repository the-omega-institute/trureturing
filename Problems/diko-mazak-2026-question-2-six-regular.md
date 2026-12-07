---
slug: diko-mazak-2026-question-2-six-regular
bibkey: diko2026even
doi: null
url: https://arxiv.org/abs/2611.41240v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Walks/NoEvenCycleRank.rank_eq_twice_maximum_matching
---

# The degree-six arm of Diko–Mazák Question 2

## Problem

> Does there exist a simple 4- or 6-regular graph admitting an ecd whose ecd index is at least 4 or 5, respectively?

Alex Diko and Ján Mazák ask this in *Even cycle decompositions of small regular graphs*, arXiv:2611.41240v1, §4, Question 2. The degree-six arm asks for a finite connected simple undirected graph with six neighbors at each vertex that admits an even cycle decomposition of index at least five. The connectedness convention comes from Section 1. [Original question](https://arxiv.org/html/2611.41240v1#Thmconjecture2) · [Issue #41438](https://github.com/the-omega-institute/trureturing/issues/41438)

A simple even cycle is a cyclic list of distinct vertices of even length at least four. The undirected edges join cyclically consecutive vertices, including the last and first. An even cycle decomposition (ECD) partitions the graph's edge set into such cycles. In a colored ECD, any two distinct cycles of the same color have disjoint vertex sets. The ECD index is the least palette size among all colored ECDs. A palette may have unused colors, so excluding a four-color ECD excludes every smaller palette. [Definitions in §1](https://arxiv.org/html/2611.41240v1#S1)

## Motivation

The paper's simple-graph census reports seven class-2 degree-six graphs at order 14, all of index four. A graph of index five would exceed the degree-six indices in that census. The repository's theorem on even cycles and maximum matchings gives related background through the symmetric difference of perfect matchings. The lower bound below uses the concrete perfect matchings of a cubic graph. [Census](https://arxiv.org/html/2611.41240v1#S4) · [Even cycles and matchings](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Combinatorics/Graph/Walks/NoEvenCycleRank.lean)

## Gap

Diko's thesis gives degree-six examples of index four and degree-eight examples of index five. The paper's Meredith expansion, when its output admits an ECD, gives index at most four in degree six. Its §6 replacement lemma preserves the seed index using a bipartite gadget. Theorem 12 requires at least one closure at the two-edge cut to have even size. The gadget closure has 21 edges and the complementary closure has 393. The latter counts the new closing edge separately from the retained base edge. Markström's degree-four insertion is a precedent for the parity mechanism. The related repository issue #39947 concerns odd-order circulants in Conjecture 5. The literature search for the degree-six threshold of five found no earlier answer in the paper, its related results cited here, or the other sources named in #41438. [Thesis entry in the paper](https://arxiv.org/html/2611.41240v1#bib.bib8) · [Theorem 28](https://arxiv.org/html/2611.41240v1#Thmtheorem28) · [Theorem 12](https://arxiv.org/html/2611.41240v1#Thmtheorem12) · [Lemma 13](https://arxiv.org/html/2611.41240v1#Thmtheorem13) · [Markström](https://doi.org/10.1016/j.disc.2011.12.007) · [Issue #39947](https://github.com/the-omega-institute/trureturing/issues/39947) · [Issue #41438](https://github.com/the-omega-institute/trureturing/issues/41438)

## Route

In the Petersen graph on labels 0 through 9, take the outer pentagon, the inner pentagram with step two on labels 5 through 9, and the spokes joining each outer vertex to the corresponding inner vertex. Replace vertex 0 by the triangle on 10, 11, 12 and attach its vertices to 1, 4, 5 respectively. Subtract one from every surviving label to obtain the cubic base on labels 0 through 11. Its lexicographically ordered edge list is

```text
(0,1) (0,5) (0,9) (1,2) (1,6) (2,3) (2,7) (3,8) (3,10)
(4,6) (4,7) (4,11) (5,7) (5,8) (6,8) (9,10) (9,11) (10,11)
```

For base edge number $j$, numbered from zero, write its endpoints as $u<v$ and set $s=12+7j$. Keep $uv$. On labels $s$ through $s+6$, insert a copy of $K_7$ with the edge $(s,s+1)$ deleted and attach it by $(u,s)$ and $(v,s+1)$. Each base vertex has three retained edges and three attachments. Each terminal in a copy has five internal neighbors and one attachment, and the other five vertices have six internal neighbors. The graph has $12+18\cdot7=138$ vertices and $18(1+20+2)=414$ edges.

The six rows below are cyclic words on the base and give an explicit lift. For each occurrence of a base edge in a row, use the direct edge if it is listed in that row's third column. Otherwise replace it with the path $(u,s,s+2,s+1,v)$, reversed when traversed from $v$ to $u$. Each base edge occurs twice and exactly one occurrence takes the direct edge.

| Color | Cyclic word on the base | Direct edges | Lifted length |
| --- | --- | --- | --- |
| 0 | (9,0,1,2,3,10) | (0,1), (0,9), (1,2), (2,3), (3,10), (9,10) | 6 |
| 1 | (9,0,5,7,2,1,6,4,11) | (1,6), (2,7), (4,6), (4,11), (5,7), (9,11) | 18 |
| 2 | (10,3,8,5,7,4,11) | (3,8), (4,7), (5,8), (10,11) | 16 |
| 3 | (0,1,6,8,5) | (0,5), (6,8) | 14 |
| 3 | (9,10,11) | None | 12 |
| 4 | (2,3,8,6,4,7) | None | 24 |

In each copy the internal edges remaining after the path $(0,2,1)$ in local labels form the three six-cycles $(0,3,1,4,5,6)$, $(0,4,2,6,3,5)$, and $(1,5,2,3,4,6)$. Add $s$ to each local label. In the listed order give the three local cycles the smallest three distinct colors other than the color of the lift through that copy. The six lifts and 54 local cycles give 60 simple even cycles in five colors. Their normalized undirected edges have multiplicity one and account for all 414 graph edges. Within each color every vertex occurs at most once across the cycles of that color.

For the lower bound, consider an arbitrary colored ECD. Every cycle crosses the two-edge cut of one copy zero or twice, since it returns to its starting side. Both attachments therefore belong to one crossing cycle. This cycle uses a single path inside the copy. All other internal edges belong to even cycles entirely inside the copy, so subtracting their lengths from the 20 internal edges gives an even internal path length. The route including the two attachments is also even. A cycle containing that route and the retained edge $uv$ would have odd length, since these two routes close a simple cycle by themselves. Thus the two routes belong to different cycles which share $u$ and $v$ and consequently have different colors.

If the palette has size four, identify its colors with $\mathbb F_2^2$ and label each base edge by the sum of its two route colors. Every label is nonzero. At a base vertex each color contributes zero or two incidences to the six edges, so the three incident base-edge labels sum to zero. If two labels agreed, the third would be zero. The labels therefore form a proper three-edge coloring. Branching on the incident edge at each first unmatched vertex enumerates eight perfect matchings. Every two of these matchings share an edge. Each color class of a proper three-edge coloring of this cubic graph would be a perfect matching. The required disjointness contradicts the enumeration.

## Falsifier

A discrepancy in the normalized edge list, degrees, connectivity, cycle shapes, edge multiplicities, or same-color vertex disjointness would invalidate the witness. A valid four-color ECD of the same graph would invalidate the lower bound. A prior equivalent answer would change the bounded literature assessment.

## Evidence

The named endpoint `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.result` exhibits a normalized edge set and a connected simple graph on `Fin 138` with decidable adjacency. It equates adjacency with membership of the normalized pair. Every neighbor finset has cardinality six. The same edge set admits a five-color ECD and excludes every four-color ECD. The palette threshold theorem `has_decomposition_iff` characterizes exactly which palette sizes work for the witness.

A spanning tree rooted at zero certifies connectivity by giving an adjacent parent of strictly smaller depth for every nonzero vertex. The decomposition certificate checks cycle shapes, edge multiplicities, and vertex disjointness within each color. For the lower bound, the formal proof uses the equivalent edge-color parity argument. If the direct edge had the attachment color, the two outside endpoints would have no further incident edges of that color. Adding the endpoints to the gadget would give a closed set for that color and increase its even internal count by three. The closed-set parity law rules this out.

## Triage

Tier 1 theorem for the degree-six arm.

## ASSUMED-UNVERIFIED

Global priority remains unverified. The cited statement is from arXiv v1. The DOI and subsequent version history remain unverified. [Preregistration #41438](https://github.com/the-omega-institute/trureturing/issues/41438)
