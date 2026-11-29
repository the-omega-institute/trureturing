---
slug: kaygorodov2026-question-26-graph-random-walk
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.result
---

# Question 26 on graph and random-walk evolution algebras

## Problem

Ivan Kaygorodov, Cándido Martín González and Antonio Viruel,
*Evolution algebras: a survey of results and a list of open problems*
(2026), §2.2.4, printed p. 24, ask:

> Prove that for every finite connected graph G one has A(G) ≅ A_RW(G) if and only if G is regular or biregular.

[Question 26](https://arxiv.org/pdf/2610.22248v1#page=24)

The isomorphism clause of Cadavid, Rodiño Montoya and Rodríguez,
Conjecture 1, fixes real coefficients and simple undirected graphs.
Their positive-length connectivity convention requires a neighbor at
every vertex. Mathlib's connectivity allows the loopless singleton, so the
formal theorem also requires a nontrivial vertex type. The extra hypothesis
ensures that the random-walk denominator is positive. Biregularity requires
two disjoint nonempty sides covering the vertices, all edges crossing the
sides, and a constant degree on each side.
[Conjecture 1](https://arxiv.org/pdf/1710.10516v2#page=10)

## Motivation

The adjacency and random-walk products use the same natural basis.
The latter rescales each square by the inverse vertex degree. The
isomorphism relation permits every real multiplication-preserving
linear equivalence.

## Gap

Theorem 2.3 of the original paper establishes the equivalence for
nonsingular graphs. Proposition 2.4 establishes the biregular
converse without a rank restriction. Proposition 2.5 treats necessity
under a monomial hypothesis. The earlier result includes regular and
complete bipartite graphs. The singular follow-up establishes
nonisomorphism for specified caterpillar, tadpole and bull graphs.
The Hilbert-space necessity argument assumes an injective adjacency
operator. Natural-vector block structure is available in Theorem 2.4
and Corollary 2.13 of Boudi, Cabrera Casado and Siles Molina.
[Original paper](https://arxiv.org/pdf/1710.10516v2) ·
[Earlier paper](https://arxiv.org/pdf/1707.05897v2) ·
[Singular families](https://arxiv.org/pdf/2405.12341v1) ·
[Hilbert extension](https://arxiv.org/pdf/2111.07399v1) ·
[Natural families](https://arxiv.org/pdf/2006.14460v1)

## Route

Write each natural basis vector as the corresponding coordinate vector.
An isomorphism F has columns p_i with positive Euclidean lengths c_i.
Coordinate summation recovers the dot product from the random-walk
product, giving orthogonality of distinct columns. Multiplying p_i by
a coordinate vector and pulling the latter back through F gives
F(n_i) = c_i² n_k / degree(k) whenever p_i(k) is nonzero.

An invertible coefficient matrix has a nonzero determinant term. Its
permutation matches each column to a nonzero coordinate and bijects
equal-neighborhood classes. Restricting the square identity to their
coordinate blocks preserves adjacency, since a nonzero class indicator
has nonzero image. The class cardinalities and adjacency give degree
preservation. Taking lengths on an oriented edge gives
c_j = c_i² / degree(i). Propagation along connected walks yields the
degree classification. Real cube roots give the reverse implication
on the two sides.

## Falsifier

A finite connected nontrivial simple real example with isomorphic
products and neither degree pattern, or an example with a specified
degree pattern and provably nonisomorphic products, would refute the
claimed equivalence.

## Evidence

The exact theorem is
`D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.result`.
The Tier 1 preregistration fixes the primary versions, the Lean statement and
the intended evidence before the first Lean build. The §3.9 audit remains unfinished. The fixed-carrier Boolean iff template
does not cover the graph-dependent telescope over all finite vertex types.
The dependent-family route still requires compiled exact source reconstruction,
a lawful realization and observation bridge, whole-family intervention and
sensitivity proofs, and actual observational dependence.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/35855) ·
[Registration issue](https://github.com/the-omega-institute/trureturing/issues/35874)

## Triage

### What the settlement shows

- **Proved.** The real equivalence holds with arbitrary adjacency rank.
  Regular graphs and biregular graphs both retain their isomorphisms,
  including connected complete bipartite graphs with singular adjacency.
  The nonsingular and monomial necessity results are special cases.
- **Proved.** The obstruction is the positive edge scaling law. Identical
  neighborhoods can mix within a block, while transport of class indicators
  still imposes the same degree constraints. Every finite connected real
  case outside the two degree patterns has nonisomorphic algebras, including
  the cited singular examples that fail both patterns.
- **Open in this delivery.** Conjecture 1 also asserts nullity of every
  homomorphism when the two algebras are nonisomorphic. The argument uses
  the inverse of a linear equivalence. The nonsingular null-homomorphism
  case remains covered by Theorem 2.3. Arbitrary noninvertible
  homomorphisms are a separate question.
- **Open in this delivery.** Other coefficient fields and infinite
  locally finite graphs have different proof obligations. The argument
  uses real positivity, finite class transport, and positive real cube
  roots. Isomorphic automorphism groups are a separate relation.

## ASSUMED-UNVERIFIED

The literature screen is bounded by the preregistered accessible sources.
Exhaustive priority and publisher/preprint equivalence remain unverified.
