---
slug: fokam-souop-bitjoka-2026-desargues-degree-five
bibkey: fokamsouopbitjoka2026deficiency
doi: 10.48550/arXiv.2611.38617
url: https://arxiv.org/abs/2611.38617v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid
---

# Fokam Souop–Bitjoka’s degree-five Desargues candidate

## Problem

> In particular, can Lemma 6.1, possibly combined with interlacing, exclude the tight candidate pair $(30,6)$ for $D$ (Remark 6.7), and which argument excludes the non-tight degree $d=5$ at order $30$?

The candidate in Problem 2 is an induced Desargues embedding in a Cayley graph of a finite abelian group of order $30$. The connection set has five elements, excludes zero, and is closed under negation. [Problem 2](https://arxiv.org/html/2611.38617v1#Thmproblem2) · [Definition 2.1](https://arxiv.org/html/2611.38617v1#S2.Thmtheorem1)

## Motivation

The weight-two and weight-three layers of the five-cube give an induced realization at order $32$ and degree $5$. The same degree at order $30$ is outside the equality case of the tight-embedding lemma. Problem 2 asks for a structural explanation of its exclusion. [Proposition 4.11](https://arxiv.org/html/2611.38617v1#S4.Thmtheorem11) · [Remark 6.7](https://arxiv.org/html/2611.38617v1#S6.Thmtheorem7.2)

The square-grid order bound gives another structural exclusion for induced abelian Cayley hosts. Its incidence estimate uses the grid boundary, while the Desargues argument uses fibers of the host involution. [Square-grid theorem](../Blueprint/D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.md)

## Gap

Fokam Souop and Bitjoka prove the minimum host order is $32$ by certified SAT. Zixuan He proves the structural exclusion of $(30,5)$ in Theorem 2, Section 3.1 of *A hand proof of the tight Desargues obstruction at order 30*, Zenodo v1.0, published December 3, 2026. His argument uses the involution quotient, bounds the number of full fibers by degree counting, and uses common-neighbor multiplicities to exclude the five-cycle, complete graph and missing-edge configurations of selected left pairs. In the six-fiber configuration the full fibers would be closed under the mixed steps, which generate the quotient. In the five-fiber missing-edge configuration the mixed-step neighbors would have to induce a four-cycle. [Theorem 5.1](https://arxiv.org/html/2611.38617v1#S5.Thmtheorem1) · [He, Theorem 2](https://doi.org/10.5281/zenodo.24765786)

## Route

The host is cyclic. Cauchy's theorem supplies elements of orders $2$, $3$ and $5$, and their sum has order $30$ by commutativity and coprimality. Split the group as $\mathbb Z/2\mathbb Z \times \mathbb Z/15\mathbb Z$ and project off the involution. Two occupants of a fiber must be adjacent because the connection set has odd size and contains the involution. These edges form an induced matching. The four external neighbors of every full fiber project to distinct single fibers. They exhaust the steps of the quotient, which generate it because the twenty labels lie above a single coset and each fiber holds at most two vertices.

Each matching edge joins disjoint pairs of points on the two Kneser sheets. Of the $5!=120$ permutations of the points, exactly $20$ put both left points before both right points for a given edge. Distinct compatible edges have a point in each crossed intersection. A permutation counted for both edges would order those two points in both directions. The events are therefore disjoint, giving at most six matching edges.

Write $A$, $B$, and $C$ for the sets of full, single, and empty fibers. The twenty labeled vertices, fifteen fibers, and six-edge bound give $(|A|,|B|,|C|)=(5,10,0)$ or $(6,8,1)$.

For five matching edges the left pairs are distinct. The five unused left pairs form a graph on the five points. For each nonedge of that graph, the point omitted by its matching edge is adjacent in the graph to both endpoints. A leaf therefore forces its neighbor to be adjacent to all four other vertices, giving a triangle with two leaves at one vertex. In the absence of leaves, positivity and the degree sum give degree two at every vertex, so the graph is a five-cycle. The proof checks pairs of eligible edges in these two normal forms, using the constraint from the omitted point.

The common-neighbor count of two full fibers in the quotient equals the sum of the two sheet counts for their matching edges. In the five-cycle case every count is one. The full fibers are then closed under the doubled steps and hence fill the quotient. In the triangle case every count is even and the edge whose left pair is the pair of leaves has count two with the other four. The latter four occupy the offsets $\pm(a+b)$ and $\pm(a-b)$ from its fiber. Two of those offsets differ by $2b$, giving an odd count.

For six full fibers, counting $24$ incidences into the eight single fibers forces exactly three full neighbors at each single fiber. Translate the empty fiber to zero. Summing the incidence equation by residue class modulo three gives full-fiber counts $(0,3,3)$ and makes every step nonzero modulo three. Now $0$ and $3$ have exactly one common neighbor, although $z\mapsto 3-z$ pairs their common neighbors without fixed points.

## Falsifier

An induced Desargues embedding into an abelian Cayley host of order $30$ with an inverse-closed connection set of size five omitting zero.

## Evidence

The Lean theorem `FokamSouopBitjokaDesarguesDegreeFive.result` proves that the type of induced embeddings from the canonical `desargues` into `SimpleGraph.addCayley (S : Set A)` is empty for every finite additive abelian group $A$ of order $30$ and every five-element connection set $S$ omitting zero and closed under negation. It uses `cyclic_equiv` to identify the host and `no_cayley_copy` to transport the embedding to the product group. The host incidences feed the two quotient contradictions in `no_contracted_copy`. Proposition 4.11 identifies the canonical bipartite Kneser graph with the Desargues graph of the paper. [Lean endpoint](../D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFive.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFive.md) · [Quotient proof](../D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveQuotient.lean) · [Proposition 4.11](https://arxiv.org/html/2611.38617v1#S4.Thmtheorem11)

## Triage

The Lean theorem addresses the single pair $(30,5)$ and applies without a host connectedness assumption. The five-cube construction realizes degree five at order $32$. He also treats $(30,6)$ and $(31,6)$ and obtains the minimum host order $32$. [Problem 2](https://arxiv.org/html/2611.38617v1#Thmproblem2) · [Proposition 4.11](https://arxiv.org/html/2611.38617v1#S4.Thmtheorem11) · [Matching proof](../Blueprint/D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveMatching.md) · [He, Theorems 1–2](https://doi.org/10.5281/zenodo.24765786)

## ASSUMED-UNVERIFIED

Whether a structural proof of this exclusion predates He’s v1.0 is unverified. [He, Theorem 2](https://doi.org/10.5281/zenodo.24765786)
