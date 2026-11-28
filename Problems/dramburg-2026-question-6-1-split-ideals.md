---
slug: dramburg-2026-question-6-1-split-ideals
bibkey: dramburg2026isomorphisms
doi: 10.48550/arXiv.2609.03288
url: https://arxiv.org/pdf/2609.03288v1#page=9
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.result
---

# Dramburg Question 6.1 on split ideals

## Problem

In *Isomorphisms of graded semiconnected algebras*, §6, Question 6.1, printed page 9, Darius Dramburg asks

> Let A• be standard graded, locally finite and semiconnected. Let
> J ⊴ be an ideal with dim(A/J) = dim(A₀). Is J necessarily split?

Definition 4.1 supplies the ambient algebra in the printed phrase “$J \trianglelefteq$”. It takes $J \trianglelefteq A$ to be a possibly ungraded two-sided ideal and defines splitting by the canonical composite $A_0 \hookrightarrow A \twoheadrightarrow A/J$ being an isomorphism.
[Versioned question](https://arxiv.org/pdf/2609.03288v1#page=9) · [Literature note](../Library/HomologicalAlgebra/dramburg2026isomorphisms.md) · [Preregistration #35399](https://github.com/the-omega-institute/trureturing/issues/35399)

## Motivation

The question asks whether scalar codimension alone forces the degree-zero algebra to survive intact in the quotient. The preceding paragraph specifies dimension over the coefficient field. In Gaddis's Definition 2, the dimension-vector notation already includes the isomorphism of the induced map, a stronger condition.
[Gaddis, Definition 2](https://arxiv.org/pdf/1712.01650v4)

## Gap

Equal scalar dimensions would make the canonical composite an isomorphism if it were injective. The missing implication is that the dimension equality forces the ideal to intersect degree zero trivially.

## Route

For a field $k$, set $A=(k[\varepsilon]/(\varepsilon^2))\times k$. In degree zero use the scalar copy of $k$ in the dual numbers together with the last factor, giving $A_0\cong k\times k$. In degree one use $k(\varepsilon,0)$, with all other pieces zero. The constant and epsilon parts give the direct sum decomposition. The epsilon line squares to zero and is preserved by multiplication by degree zero. Degrees zero and one span $A$ and generate it as an algebra. Each piece is finite-dimensional and $A_0$ is semisimple.

## Falsifier

Take $J$ to be the kernel of the first projection, namely $0\times k$. The quotient is isomorphic to the dual numbers, so $\dim_k(A/J)=\dim_k(A_0)=2$. The nonzero idempotent $(0,1)$ belongs to $A_0\cap J$. The canonical composite therefore fails injectivity for the same ideal that satisfies the dimension equality.

## Evidence

The public definition `claim : Prop` ranges over fields and algebras in `Type 0`. It uses an internal integer grading, vanishing negative pieces, a semisimple degree-zero algebra, generation by degrees zero and one, and module finiteness of each piece. For every two-sided ideal with the scalar rank equality it asserts bijectivity of the canonical composite. Bijectivity of that algebra homomorphism expresses the isomorphism condition.

The sole public theorem `D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.result` proves the literal negation of `claim` using $k=\mathbb Q$. The private construction works over any field in its carrier universe.
[Lean module](../D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.lean) · [Blueprint](../Blueprint/D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.md)

## Triage

- **Proved.** The Lean construction checks the grading, standard generation, local finiteness and semisimple degree zero. The private declarations `both_ranks` and `killed_idempotent` establish the rank equality and the nonzero element killed by the composite for the same ideal. These facts supply the refutation in `result`.

## ASSUMED-UNVERIFIED

The bounded literature search is described in the preregistration. Publication priority remains unverified.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35399)
