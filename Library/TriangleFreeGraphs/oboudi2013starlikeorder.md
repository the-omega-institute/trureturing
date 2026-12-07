---
bibkey: oboudi2013starlikeorder
authors: Mohammad Reza Oboudi
year: 2013
title: On the largest real root of independence polynomials of graphs, an ordering on graphs, and starlike trees
doi: 10.48550/arXiv.1303.3222
url: https://arxiv.org/abs/1303.3222v1
claim: "Section 6, Conjecture 3 asks for an equivalence between strict lexicographic order on arm tuples and the reversed strict independence-polynomial order on the corresponding trees."
strata_touched:
  - D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation
license: citation-only
triage: anchor
---

# Oboudi's ordering on starlike trees

## Verified locator

DOI: 10.48550/arXiv.1303.3222

Source: https://arxiv.org/abs/1303.3222v1

The statement is Conjecture 3 in §6, printed p. 13 of arXiv:1303.3222v1.
The same page gives Theorem 14, which establishes the graph comparison
under the stronger majorization hypothesis. [Original preprint](https://arxiv.org/pdf/1303.3222v1)

Immediately before Conjecture 3, Oboudi writes, “We guess that $(T_{n,k},\succeq)$ is a totaly ordered set.” The family display uses $\sum_i n_i=n$. By the tree definition in §4 the vertex order is $n-k+1$. The weak comparison is the interval inequality in §3, printed p. 4. [Family and guess](https://arxiv.org/pdf/1303.3222v1#page=13) · [Weak comparison](https://arxiv.org/pdf/1303.3222v1#page=4)

## Definitions used in Conjecture 3

The abstract and §§1–2 define the independence polynomial by counting
independent vertex sets of each size, including the empty set. The
strict relation $G\succ H$ requires distinct independence polynomials
and $I(G,x)\le I(H,x)$ throughout $[\xi(G),0]$, with $\xi(G)$ the greatest
real root of $I(G,x)$.

The definition introducing Figure 3 is in §4, printed p. 6. It uses a vertex of degree $k$ whose
deletion leaves disjoint paths on $n_i-1$ vertices. Each $n_i$ includes
the center, so the tree's order is $\sum_i n_i-k+1$. Section 5 defines
strict lexicographic order and distinguishes it from the prefix-sum
inequalities in majorization. Conjecture 3 uses two sorted tuples with
entries at least two, two trees of the same order and maximum degree,
and the reversed direction $T(m_1,\ldots,m_k)\succ T(n_1,\ldots,n_k)$.
