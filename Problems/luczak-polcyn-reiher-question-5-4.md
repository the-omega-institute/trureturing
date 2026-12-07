---
slug: luczak-polcyn-reiher-question-5-4
bibkey: luczak2024strongbrandtthomasse
doi: 10.48550/arXiv.2406.10745
url: https://arxiv.org/abs/2406.10745v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.result
---

# Łuczak–Polcyn–Reiher Question 5.4

## Problem

> Let G be a maximal triangle-free graph on n vertices such that δ(G) ≥ n/3,
> but at least one vertex of G has degree larger than n/3. Does it follow that
> G is a blow-up of either an Andrásfai or a Vega graph?

[Question 5.4, arXiv:2406.10745v1, p. 38](https://arxiv.org/pdf/2406.10745v1#page=38) · [Preregistration #38909](https://github.com/the-omega-institute/trureturing/issues/38909)

## Motivation

This asks whether a single strict degree inequality suffices at the one-third minimum degree boundary.

## Gap

The source asks for the classification under these mixed weak and strict inequalities.

## Route

Use the cycle on vertices 0 through 5, the path 6–7–8, and the six
attachments 6–0, 6–3, 7–1, 7–4, 8–2, 8–5. The graph is triangle-free
and each nonedge has a common neighbor. Its minimum degree is 3 and
vertex 7 has degree 4. Distinct open neighborhoods force any surjective
adjacency-preserving and reflecting quotient to be injective. For a finite
base, choose a bijection to Fin of its cardinality, transport adjacency
along the inverse, and compose the quotient with that bijection.
Surjectivity and the adjacency equivalence are preserved. The Andrásfai orders are
3i−1 with i ≥ 1, and the Vega orders are 3i−1+8−μ−ν with i ≥ 2 and
μ,ν in {0,1}. Neither allows order 9. This excludes all simple base
graphs of these orders, hence the two source families.

## Falsifier

The nine-vertex graph simultaneously satisfies maximal triangle-freeness,
3·minDegree ≥ 9 and 3·degree(7) > 9, and excludes every blow-up of a
source-family order.

## Evidence

The result is
`D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.result`.
Its type is the negation of the enlarged universal claim.
Maximality is Mathlib's edge-inclusion maximality on the same carrier.
The source blow-up convention uses nonempty independent fibers and
complete bipartite adjacency exactly over base edges, corresponding
to the formal surjective adjacency quotient.
Brendan McKay’s [Ramsey (3,5,9) catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)
contains this graph in [r35_9.g6](https://users.cecs.anu.edu.au/~bdm/data/r35_9.g6),
line 78, graph6 `H?qahro`. The isomorphism sends vertices 0 through 8
to catalogue vertices (4,0,5,6,3,7,1,8,2). It is also isomorphic to the
induced subgraph obtained by deleting 7, 9 and 11 from the k=2 Cayley
graph on Z/12Z with differences ±2 and ±3 in [§5.1 of the source](https://arxiv.org/html/2406.10745v1#S5.SS1).
The contribution here is the formally verified use of the graph as a
counterexample to Question 5.4.

The repository records the question as refuted by this frozen result under
the open-problem-resolution basis. The sole public theorem is the designated
refutation result and is exempt from four-slot registration.

## Triage

First-tier external question. The explicit counterexample shows that
replacing strict minimum degree by the weak minimum degree condition
with one strict vertex can lose the classification. The minimum possible
counterexample order and alternative sufficient degree conditions remain open here.

## ASSUMED-UNVERIFIED

Literature completeness and independent priority remain unverified.
The source and literature search scope is recorded in [#38909](https://github.com/the-omega-institute/trureturing/issues/38909).
