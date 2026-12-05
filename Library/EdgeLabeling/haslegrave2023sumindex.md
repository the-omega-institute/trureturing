---
bibkey: haslegrave2023sumindex
authors: John Haslegrave
year: 2023
title: Sum index, difference index and exclusive sum number of graphs
doi: 10.1007/s00373-023-02624-0
url: https://arxiv.org/abs/2104.06959v3
claim: "Question 5.1 asks whether the bipartite index gap is unbounded. Question 5.4 asks whether the exclusive sum number can be unbounded with bounded sum index."
strata_touched:
  - D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums
license: citation-only
triage: anchor
---

## Verified locator

DOI: 10.1007/s00373-023-02624-0

Source: https://arxiv.org/abs/2104.06959v3

## Source definitions and question

On pp. 1–2, the sum index is the least number of distinct edge sums over injective
integer labels. An exclusive sum labelling of the augmented graph uses
positive integer labels and has working vertices exactly among the added isolates.
At the minimum, each added vertex is working. Proposition 1.3 on pp. 2–3
identifies the number of added vertices with the minimum size of a positive set
of sums that determines adjacency between distinct original vertices.

Question 5.4, p. 9:

> Do there exist graphs with arbitrarily large exclusive sum number and bounded sum index?

The journal version numbers this Question 3. [Versioned PDF](https://arxiv.org/pdf/2104.06959v3#page=9)

## Proposition 1.3 converse

Disjointness does not suffice for the direct labelling in the printed proof.
For \(S=\{1,2,4\}\) and \(T=\{3\}\), the added label \(3\) would be adjacent to
the original label \(1\) because their sum is the original label \(4\).
Discard sums in \(T\) unused by distinct pairs in \(S\). Translating \(S\)
into an interval \([L,L+D]\) with \(L>2D\) and shifting \(T\) by twice
the same amount makes all mixed and added–added sums exceed every label.
Each added vertex is then isolated and working. This gives the converse
without assuming that the original two sets were disjoint.

## Question 5.1 and the bipartite index gap

Section 1 defines the sum and difference indices as separate minima of the
distinct edge-sum and absolute edge-difference counts over injective integer
vertex labels. On printed page 9, Question 5.1 asks whether the signed gap
dif(G) − ⌈sum(G)/2⌉ can be arbitrarily large on bipartite graphs. The preceding
paragraph describes a tree with gap one. The unbounded gaps in Sections 2
and 3 come from non-bipartite graphs. [Question 5.1](https://arxiv.org/pdf/2104.06959v3#page=9)
