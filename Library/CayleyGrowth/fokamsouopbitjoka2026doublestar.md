---
bibkey: fokamsouopbitjoka2026doublestar
authors: Rigobert Fokam Souop and Laurent Bitjoka
year: 2026
title: "Minimum Abelian Cayley Hosts: Complete Multipartite Graphs, Double Stars, and a Lower Bound for the Tree Problem of Babai and Sós"
doi: 10.48550/arXiv.2611.38607
url: https://arxiv.org/abs/2611.38607v1
claim: Section 9, Problem 1 asks whether the rounded Kneser minimum and the enlargement minimum coincide for all positive double-star leaf counts. Proposition 4.4 constructs a cyclic square-grid host of order r(r+2), and Problem 6 asks whether this is minimal for every r at least three.
strata_touched:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic
  - D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid
license: citation-only
triage: anchor
---

# Minimum Abelian Cayley Hosts

## Double stars

Definition 1.1 defines $\eta(G)$ as the least order of a finite abelian group whose Cayley graph contains $G$ as an induced subgraph. In §6, $D_{a,b}$ has an edge between its two centers and has $a$ and $b$ attached leaves, respectively. Theorem 6.1 gives the two construction bounds for every positive pair. Theorem 6.4 defines $L_*$ with $1\le h\le a+b-1$ and proves the graph lower bound. Theorem 6.8 defines $U$ by minimizing over $A\ge a$ and $B\ge b$, derives the graph upper bound by enlarging the leaf counts, and checks arithmetic equality for $1\le b\le a\le150$. Corollary 6.5 already proves the exact host order when the smaller leaf count divides the larger, including equal counts. [Definition 1.1](https://arxiv.org/pdf/2611.38607v1#page=1) · [Theorem 6.1](https://arxiv.org/pdf/2611.38607v1#page=7) · [Theorem 6.4 and Corollary 6.5](https://arxiv.org/pdf/2611.38607v1#page=9) · [Theorem 6.8](https://arxiv.org/pdf/2611.38607v1#page=10)

> Determine whether the two arithmetic functions $L_*(a,b)$ and $U(a,b)$ are equal for all positive integers $a,b$.

The Lean theorem proves the arithmetic equality. The graph consequence $\eta(D_{a,b})=L_*(a,b)=U(a,b)$ follows from that equality and the paper's graph bounds. The earlier preprint treats the balanced case separately. [Problem 1](https://arxiv.org/pdf/2611.38607v1#page=15) · [Earlier preprint](https://arxiv.org/pdf/2609.01486v2#page=13)

## Square grids

Definition 1.1 minimizes the order of a finite abelian host with a symmetric connection set omitting zero and an induced embedding. Lemma 2.5(i) counts the edges out of the image. Proposition 4.4 gives the cyclic construction for square grids, and the paragraph following it reports the exact values 15 and 24 at sides three and four. Problem 6 asks whether the order is exactly $r(r+2)$ for every $r\ge 3$. [Definition 1.1](https://arxiv.org/html/2611.38607v1#S1.Thmtheorem1) · [Lemma 2.5](https://arxiv.org/html/2611.38607v1#S2.Thmtheorem5) · [Proposition 4.4](https://arxiv.org/html/2611.38607v1#S4.Thmtheorem4) · [Reported values](https://arxiv.org/html/2611.38607v1#S4.p8) · [Problem 6](https://arxiv.org/html/2611.38607v1#Thmproblem6)

## Verified locator

Section 9, Problem 1 is on printed p. 15 of v1. The two definitions are in Theorem 6.4 on p. 9 and Theorem 6.8 on pp. 10–11. [Pinned arXiv version](https://arxiv.org/abs/2611.38607v1) · [DOI 10.48550/arXiv.2611.38607](https://doi.org/10.48550/arXiv.2611.38607)

Proposition 4.4 and the reported orders 15 and 24 are on printed pp. 6–7 of v1. Section 9, Problem 6 is on printed p. 16. [Proposition 4.4](https://arxiv.org/html/2611.38607v1#S4.Thmtheorem4) · [Problem 6, printed p. 16](https://arxiv.org/pdf/2611.38607v1#page=16)
