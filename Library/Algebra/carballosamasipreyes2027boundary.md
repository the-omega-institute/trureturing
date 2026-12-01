---
bibkey: carballosamasipreyes2027boundary
authors: Walter Carballosa, Marcos Masip, and Francisco A. Reyes
year: 2027
title: On the boundary polynomial of a graph
doi: 10.1016/j.disc.2026.115380
url: https://arxiv.org/abs/2505.04092v1
claim: "Theorem 2.1 of arXiv v1 gives multiplicativity over connected components. Theorem 2.2(vii) recovers the number of two-vertex components from the first two positive-degree coefficients of the empty-boundary specialization."
strata_touched:
  - D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor
license: citation-only
triage: anchor
---

# Carballosa, Masip, and Reyes on the boundary polynomial

## Verified locator

*Discrete Mathematics* **350**(1), January 2027, article 115380.
Crossref confirms the bibliographic record.
[DOI 10.1016/j.disc.2026.115380](https://doi.org/10.1016/j.disc.2026.115380)
· [Crossref record](https://api.crossref.org/works/10.1016/j.disc.2026.115380)

The arXiv v1 PDF was opened. Section 2, equations (1) and (2),
define the boundary polynomial and its coefficients. Theorem 2.1
appears on page 4, Theorem 2.2(vii) on page 5, and Theorem 2.5 on
page 8. The text ends with §3 and the references.
[arXiv:2505.04092v1 record](https://arxiv.org/abs/2505.04092v1)
· [Versioned PDF](https://arxiv.org/pdf/2505.04092v1)

## Results in the preprint

For a finite simple graph $G$, the outer boundary of a vertex subset
$S$ consists of the vertices outside $S$ with a neighbor in $S$.
The coefficient $B_{i,j}$ counts subsets of size $j$ with outer
boundary size $i$. Theorem 2.1 gives $B_G=\prod_C B_C$ over the
connected components $C$ of $G$. Theorem 2.2(iii) and (vii) gives
the counts of isolated vertices and $K_2$ components as $B_{0,1}$
and $B_{0,2}-\binom{B_{0,1}}2$, respectively. An empty-boundary
two-vertex set is either a two-vertex component or a pair of
isolated vertices. Theorem 2.5 gives the isolated-vertex criterion
$(1+y)\mid B_G$ if and only if $G$ has an isolated vertex.
[Preprint, §2](https://arxiv.org/pdf/2505.04092v1)

## Reported journal question and solution

A reported publisher-indexed reading attributes to Problem 4.3 the
existential question whether some finite connected $H\ne K_1$ has
the following property for every finite simple graph $G$.
The graph $H$ occurs as a connected component of $G$ if and only
if $B_H$ divides $B_G$. This is a paraphrase. The publisher's
article page and PDF returned HTTP 403 during verification.
The available index excerpt confirms an added discussion in the
journal abstract, and independently accessible preprint mirrors
show the submitted version. The source review could not verify
the published question's exact wording, number, quantifiers, or
coefficient ring. [Journal article](https://www.sciencedirect.com/science/article/pii/S0012365X26004048)
· [Preprint mirror](https://ar5iv.labs.arxiv.org/html/2505.04092v1)

For the reported existential formulation, the solution gives
$H=K_2$. It proves the converse to the product implication for
this witness and the exact multiplicity of $B_{K_2}=1+2xy+y^2$.
The multiplicity is the number of $K_2$ components over the integers
and in characteristic zero, including multiplicity zero for the
graph on no vertices. In characteristic two, two isolated vertices
already give the factor. The written proof derives parity
constraints from the integral polynomial quotient and uses a
complement involution on induced deletions to exclude larger
connected graphs. [Complete proof](../../Problems/carballosa-masip-reyes-boundary-polynomial-k2.md)
· [Problem #37688](https://github.com/the-omega-institute/trureturing/issues/37688)

## Related results and literature scope

- Preen and Murray's *Bivariate Domination Polynomial*, Definition 1,
  gives the same invariant with the variables exchanged. Its equation
  (2) gives the product for disjoint unions. [Versioned text](https://arxiv.org/pdf/1708.03890v1)
- Ok and Tittmann's *The Bipartition Polynomial of a Graph* recovers
  all component orders by a specialization in Corollary 4. Their
  display on page 5 also gives the boundary polynomial as the
  specialization $\mathcal B(G;y,1-x,-1)$ of their bipartition
  polynomial. [Versioned text](https://arxiv.org/pdf/1702.03546v1)
- Masip's *Graph Theoretic Framework of Dynamical Systems Through the
  Boundary Polynomial* uses the earlier coefficient information.
  Corollary 3.7 applies the $B_{0,2}$ criterion in a setting with
  no isolated vertices. [Versioned text](https://arxiv.org/pdf/2603.29350v1)

The bounded review of these papers, the bipartition polynomial of
Dod, Kotek, Preen, and Tittmann, and citation indexes located no prior
proof of the $K_2$ divisibility converse. Completeness of the review
and the priority of the converse remain unverified.
[Dod et al.](https://doi.org/10.7151/dmgt.1808)
