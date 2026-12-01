---
slug: dubinsky-chao-massri-taubin-spanning-cycle-intersection
bibkey: dubinsky2024lowerbounds
doi: 10.48550/arXiv.2404.17428
url: https://arxiv.org/abs/2404.17428v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/DirectedAllMinorsMatrixTree
---

# The spanning-tree cycle intersection comparison

## Problem

If a finite simple graph $G$ is $\nu$-regular and a finite simple graph $H$
is connected with the same number of vertices and edges, then
$\cap(G)\le\cap(H)$. The invariant $\cap$ minimizes over spanning
trees the number of unordered pairs of distinct fundamental cycles that
share a tree edge. A $\nu$-regular graph has a universal vertex and the
degrees after deleting it are the quotient of $2\nu$ by $n-1$ or one
greater, where $\nu=m-n+1$. [Conjecture 17, p. 9](https://arxiv.org/pdf/2404.17428v1#page=9)
· [Conjecture 22, p. 10](https://arxiv.org/pdf/2301.07643v2#page=10)

## Motivation

A fundamental cycle basis comes from the chords of a spanning tree.
Its pairwise edge intersections govern the sparsity of the associated
intersection matrix. The Matrix Tree motivation anchor concerns spanning
tree enumeration. The comparison selects a preferred graph at fixed
order and size by minimizing intersections among the trees' fundamental bases.

## Gap

Chen–Chao prove that the star minimizes the score within a graph with a
universal vertex. De Caria Di Fonzo gives another proof of that theorem.
Su studies outerplanar graphs. The later pinned preprint's Theorem 12
gives a weaker general lower bound. The bounded literature and repository
searches recorded in the Tier 1 preregistration found no prior resolution
of this fixed-order and fixed-size comparison. [Preregistration #37506](https://github.com/the-omega-institute/trureturing/issues/37506)
· [Chen–Chao](https://doi.org/10.1016/j.dam.2022.06.030)
· [De Caria Di Fonzo](https://doi.org/10.1016/j.dam.2024.01.018)
· [Su](https://doi.org/10.1016/j.dam.2023.11.011)

## Route

The two terminal edges of a chord path determine the chord. Deleting one
terminal edge identifies the outer endpoint by the side containing the
other terminal edge. If $d_e$ chords have terminal edge $e$, then
$\sum_e d_e=2\nu$. The sets of unordered pairs in the terminal fibers are
disjoint, so $\sum_e\binom{d_e}{2}$ is a lower bound for the tree score.
For $2\nu=q(n-1)+r$, summing the nonnegative products
$(d_e-q)(d_e-q-1)$ gives the bound $(n-1)\binom q2+qr$.
The star attains it because its tree paths have two edges, its terminal
fibers account for every intersecting pair, and the leaf degrees give
balanced fiber sizes.

## Falsifier

A pair of graphs satisfying the order, size, regularity and connectivity
premises with $\cap(G)>\cap(H)$ would falsify the comparison.

## Evidence

`D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.result`
quantifies over two independent finite vertex types with native
`SimpleGraph`, an actual spanning tree subtype and two-element subsets
of its chords. [Later paper](../Library/GraphInvariants/dubinsky2024lowerbounds.md)
· [Earlier paper](../Library/GraphInvariants/dubinsky2024threeaspects.md)

## Triage

### What the settlement shows

The proof of `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.result`
gives the published sharp lower bound for each spanning tree and equality
for the regular graph's star. Thus Corollary 18 of the later source and
Corollary 23 of the earlier source follow for positive $n-1$. If the
ambient graph is a tree, no chord contributes and every score is zero.
A separate one-vertex argument gives zero for both graphs without using
the published division.

## ASSUMED-UNVERIFIED

Some publisher full texts and citation results were unavailable to the
bounded audit. Worldwide priority remains unverified.
