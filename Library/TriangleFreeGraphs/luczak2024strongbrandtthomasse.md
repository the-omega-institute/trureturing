---
bibkey: luczak2024strongbrandtthomasse
authors: Tomasz Łuczak, Joanna Polcyn, and Christian Reiher
year: 2024
title: Strong Brandt–Thomassé Theorems
doi: 10.48550/arXiv.2406.10745
url: https://arxiv.org/abs/2406.10745v1
claim: "Definition 1.1 defines the sequence property D_k; Conjecture 5.2 asks for a finite induced-forbidden-family description of the maximal triangle-free D_4 class, and Conjecture 5.3 asks for a finite maximal triangle-free graph satisfying D_3 and failing D_4. Question 5.4 asks about the one-third minimum degree boundary with a strictly higher degree at one vertex."
strata_touched:
  - D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation
  - D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample
  - D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation
license: citation-only
triage: anchor
---

# Łuczak, Polcyn, and Reiher, *Strong Brandt–Thomassé Theorems*

## Verified locator

- DOI `10.48550/arXiv.2406.10745`
- [arXiv:2406.10745v1](https://arxiv.org/abs/2406.10745v1)

## Source statements

[Definition 1.1, arXiv:2406.10745v1, p. 3](https://arxiv.org/pdf/2406.10745v1#page=3)
counts positions in arbitrary sequences of length $3m$, including repeats,
for each $1 \le m \le k$. It requires a vertex adjacent to at least $m+1$
positions.

> There exists a finite family ℱ of graphs such that 𝔇₄ is the class of
> maximal triangle-free graphs with at least two vertices not possessing
> induced subgraphs in ℱ.

[Conjecture 5.2, arXiv:2406.10745v1, Section 5.1, p. 37](https://arxiv.org/pdf/2406.10745v1#page=37)
is represented by the closed `InducedBasisRefutation.claim`. Its literal
negation is the candidate `InducedBasisRefutation.result`: an induced pair
of maximal triangle-free graphs violates relative induced heredity of D₄.
The proof recomputes finite adjacency and integer-weight identities in Lean
and proves the arbitrary-length position-counting argument directly. It does
not assume the classification theorem as an axiom.

Theorem 1.2 of this exact preprint version gives the Andrásfai/Vega blow-up
classification. The nonempty-fiber hypotheses remain part of that source
statement. The counterexample uses the thirteen-vertex Vega template from
Section 4, pp. 10–11, and an induced eleven-vertex deletion. Refuting the
induced-basis conjecture does not refute the classification.

> There is a finite maximal triangle-free graph G satisfying D₃ but not D₄.

[Conjecture 5.3, arXiv:2406.10745v1, p. 37](https://arxiv.org/pdf/2406.10745v1#page=37)

The paper supplies the conjecture and the sequence property. The Clebsch
graph argument proves the finite existence claim.

> Let G be a maximal triangle-free graph on n vertices such that δ(G) ≥ n/3,
> but at least one vertex of G has degree larger than n/3. Does it follow that
> G is a blow-up of either an Andrásfai or a Vega graph?

[Question 5.4, arXiv:2406.10745v1, p. 38](https://arxiv.org/pdf/2406.10745v1#page=38)

Sections 1.1, 3 and 4 define nonempty blow-up fibers, Andrásfai orders
3i−1, and Vega orders 3i−1+8−μ−ν with i ≥ 2 and μ,ν ∈ {0,1}.

## Version and attribution boundary

The source locators and claim above refer to arXiv:2406.10745v1. The journal
identity DOI `10.1002/jgt.70117` is known, but independent comparison with
the journal text remains unresolved because its full-text routes returned
HTTP 403. No assertion of journal numbering or verbatim agreement follows.
The Conjecture 5.3 result is prior repository work; it is not a new outcome
of the Conjecture 5.2 argument. The Conjecture 5.2 argument does not concern Question 5.4.
