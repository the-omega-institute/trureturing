---
slug: fokam-souop-bitjoka-2026-degree-forcing-lattice
bibkey: fokamsouopbitjoka2026deficiency
doi: 10.48550/arXiv.2611.38617
url: https://arxiv.org/abs/2611.38617v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaPrescribedOrders
  - D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree
---

# Fokam Souop–Bitjoka Problem 3, classification of degree-forcing graphs

## Problem

> Which graphs are nontrivially degree-forcing at some level above $\Delta(F)+2$?

At level $d$, nontrivial degree forcing means $\Delta(F)\le d$ and a finite threshold beyond which no connected graph containing an induced copy of $F$ embeds as an induced subgraph of a finite abelian Cayley graph of degree $d$. The connection set is symmetric, omits zero, and has cardinality $d$. [Problem 3](https://arxiv.org/html/2611.38617v1#Thmproblem3) · [Definition 2.1](https://arxiv.org/html/2611.38617v1#S2.Thmtheorem1)

## Criterion

Set $d_0=\Delta(F)+3$. In each component fix a root and walks to its vertices. Enumerate involutions of the $d_0$ generator slots and arc colorings that respect inversion. Take the integer span of the inverse relations and the discrepancies between the differences of walk labels and the colors of oriented edges. A pattern passes when its quotient keeps the slots distinct and nonzero and realizes each component as an induced subgraph. Then $F$ forces at some degree above $\Delta(F)+2$ exactly when every passing lattice at $d_0$ has rank $d_0$. [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.lean)

At each fixed degree, an infinite passing quotient allows the components to be placed by translation and simultaneously separated in arbitrarily large finite quotients. If all passing quotients are finite, their orders give a uniform bound. Adding one vertical involution on the product of the host with $\mathbb Z/2\mathbb Z$ preserves the original induced layer, so unboundedness propagates to every larger degree. The maximum degree is zero for the empty graph. [Related cycle presentation](https://arxiv.org/html/2609.01486v3#S9) · [Connected reduction, Lemma 2.3](https://arxiv.org/html/2611.38617v1#S2.Thmtheorem3)
