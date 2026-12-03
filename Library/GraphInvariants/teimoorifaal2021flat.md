---
bibkey: teimoorifaal2021flat
authors: H. Teimoori Faal
year: 2021
title: On Clique Roots of Flat Graphs
doi: 10.48550/arXiv.2112.09721
url: https://arxiv.org/abs/2112.09721v1
claim: "Theorem 3.3 (p. 5) asserts real-rootedness for K₄-free flat graphs, and Question 4.1 (p. 6) asks for an algorithmic proof. Conjecture 1 (p. 6) asserts real-rootedness and a root −1 of multiplicity 2 for 2-connected K₅-free flat graphs without isolated triangles."
strata_touched:
  - D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatCliqueRoots
  - D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation
license: citation-only
triage: anchor
---

# Teimoori Faal, *On Clique Roots of Flat Graphs*

## Verified locator

DOI: https://doi.org/10.48550/arXiv.2112.09721

Source: https://arxiv.org/abs/2112.09721v1

The source is version 1. Equation (1) and the empty-clique convention appear on
page 1, and Definition 2.1 states the clique-polynomial definition on page 2.
Definitions 2.2 and 2.3 and Theorem 3.1 are on page 4. Theorems 3.2 and 3.3
are on page 5. Question 4.1, Definition 4.1, and Conjecture 1 are on page 6.
[Versioned PDF](https://arxiv.org/pdf/2112.09721v1)

## Source statements

Page 1:

> For a given graph G, a complete subgraph of G with i-vertices (i ≥ 1) is called an i-clique of G.

Equation (1) defines C(G, x) = ∑_{k=0}^{ω(G)} c_k(G)x^k, followed by:

> where by convention c₀(G) is taken to be 1 for any simple graph G.

Definition 2.2, page 4:

> A graph G is called flat if every edge of G belongs to at most two triangles of G.

Definition 2.3 on page 4 calls an edge isolated when its endpoints have no
common neighbor.

Theorem 3.3, page 5:

> Let G be a K₄-free flat graph. Then, the graph G has only clique roots.

Question 4.1, page 6:

> Can we give an algorithmic proof of Theorem 3.3?

Definition 4.1, page 6:

> For a triangle δ = {u, v, w} ⊂ V(G), the value of δ in G denoted by val_G(δ) is defined by val_G(δ) = N_G(u) ∩ N_G(v) ∩ N_G(w). Moreover, a triangle is called isolated if its triangle value is zero.

Conjecture 1, page 6:

> The class of 2-connected K₅-free flat graphs without isolated triangles has only clique roots. In particular, this class has always the clique root r = −1 of multiplicity 2.

Page 4:

> we will call a real root of C(G, x) a clique root of G.

## Scope

For Theorem 3.3 and Question 4.1, the formal refutation uses two octahedra
sharing one vertex. This connected K₄-free flat graph has two triangles on
each edge, and its clique polynomial 1+11x+24x²+16x³ has discriminant −1664.
The theorem is false, so the requested algorithmic proof has no sound
form under its stated hypotheses.
[Theorem 3.3 dossier](../../Problems/teimoori-faal-2021-flat-graph-clique-roots-theorem-3-3.md)

For Conjecture 1, the formal refutation uses the graph on twelve vertices
whose four complete blocks are {0,1,4,5}, {1,2,6,7}, {2,3,8,9}, and
{3,0,10,11}. It meets the conjecture's graph hypotheses and its clique
polynomial 1+12x+24x²+16x³+4x⁴ has a nonreal complex zero. The formal proof
uses the real-rootedness clause.
[Conjecture 1 dossier](../../Problems/teimoori-faal-2021-flat-graph-clique-roots-conjecture-1.md)

The preregistration's literature screen found no settlement of Conjecture 1. Completeness of that screen is ASSUMED-UNVERIFIED.
