---
slug: alikhani-soltani-2016-square-automorphisms
bibkey: alikhanisoltani2016distinguishing
doi: 10.48550/arXiv.1604.03839
url: https://arxiv.org/abs/1604.03839
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation
---

# Automorphisms of a graph and its square

## Problem

Conjecture 2.17 proposes equality of the automorphisms of a connected
finite simple graph and its square under two independent conditions.
Clause (i) assumes radius r and diameter d with r < d ≤ 2r − 2.
Clause (ii) assumes bipartiteness and radius greater than two.
The square joins distinct vertices at shortest-path distance at most two.
[Conjecture 2.17](https://arxiv.org/pdf/1604.03839v1#page=7) · [Preregistration #45168](https://github.com/the-omega-institute/trureturing/issues/45168)

## Motivation

The frozen multiset antidimension refutation uses a certified table of
native shortest-path distances on a finite graph. Here the same structure
of distance certificate determines the square as well as eccentricities.
[Frozen motivation](../D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.lean)

## Gap

Passing to the square retains whether distances between distinct vertices
are at most two. An automorphism preserving this relation can move an edge
to a pair whose original distance is two.

## Route

Use the cycle 0–1–2–3–4–5–0 and the extra edge 06. The Lean proof checks
that each target's label is zero there, changes by at most one along an
edge, and has a descending edge from each other vertex. Induction bounds
every Mathlib walk and constructs an attaining walk, so the labels equal
the native extended shortest-path distance. Define the square on the
same carrier and compare the underlying permutations of native graph
isomorphisms on that carrier.

## Falsifier

A connected graph satisfying either clause falsifies it if a permutation
preserves all square adjacencies and sends an original edge to a nonedge.
The same graph and permutation can falsify both clauses when both sets of
hypotheses hold.

## Evidence

The eccentricities in order are 3, 3, 3, 4, 3, 3, 4. The radius is 3
and the diameter is 4. The bipartition has sides {0,2,4} and {1,3,5,6}.
The permutation (0 1)(3 4) preserves the three omitted square pairs 03,
14 and 25 on the cycle and preserves the square neighbors {0,1,5} of
vertex 6. It sends edge 06 to nonedge 16. The Lean source proves
`refutes_clauseI` and `refutes_clauseII` separately and uses both in
`result : Not claim`.
[Lean proof](../D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.lean)

## Triage

- **Proved (Theorem 2.2(i)).** For a connected graph and every integer
  k ≥ 2, Aut(G) ≤ Aut(Gᵏ) as groups of permutations of the same
  vertices. An automorphism and its inverse send walks to walks of equal
  length, so they preserve shortest-path distances and hence the
  distance-at-most-k adjacency test on distinct vertices. In
  particular, a vertex coloring that distinguishes G² also distinguishes
  G, giving D(G) ≤ D(G²). Corollary 2.3(i) derives this bound for all
  k ≥ 2 directly from the inclusion.
  [Theorem 2.2(i) and Corollary 2.3(i), p. 3](https://arxiv.org/pdf/1604.03839v1#page=3)
- **Proved (Lean witness).** The inclusion for the square is strict
  even when both hypotheses are imposed together. The same connected
  bipartite graph has r = 3 and d = 4, so 3 < 4 ≤ 2·3 − 2 and r > 2.
  The certified square automorphism (0 1)(3 4) sends edge 06 to 16,
  whose original distance is two. The square merges distances one and
  two into a single adjacency relation, and this permutation exploits
  that loss. Equality holds exactly when every square automorphism
  preserves the original edge set. The paper asks which graphs have
  equality. This example rules out the two proposed tests, even in
  combination, as sufficient conditions for that characterization.
  [Conjecture 2.17 and the characterization question, p. 7](https://arxiv.org/pdf/1604.03839v1#page=7) · [Lean witness](../D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.lean)
- **Unresolved by these bounds.** What is the least order of a
  counterexample satisfying both hypotheses and having minimum degree
  at least two? The following bounds reduce the question to orders
  seven through nine.
  - **Proved (lower bound).** The hypotheses require r ≥ 3 and d ≥ 4.
    A length-four geodesic needs five vertices. If a geodesic spans
    the graph on five or six vertices, the graph is a path. The
    five-vertex path has radius two, and the six-vertex path has
    r = 3 and d = 5, which violates d ≤ 2r − 2. The remaining case
    has six vertices and diameter four. The sixth vertex must attach
    to the length-four geodesic. Any attachment at an internal vertex
    puts it within distance two of the midpoint, giving radius at
    most two. Attaching only at one endpoint gives the six-vertex
    path, and attaching at both gives the six-cycle of diameter three.
  - **Proved (upper bound).** Replace vertices 0 and 1 of the Lean
    witness by two independent copies each and replace each original
    edge by all edges between its vertex sets. This nine-vertex graph
    is connected and bipartite. Its former leaf has two neighbors, and
    all other vertices have at least two. Distances between copies of
    distinct original vertices equal the original distances, since
    paths project to walks and original shortest paths lift. Two
    copies of the same vertex have distance two. Thus r = 3 and
    d = 4 still hold. The two copies of each doubled vertex are
    adjacent in the square. Swapping the copy sets of 0 and 1
    bijectively and swapping 3 and 4 therefore preserves square
    adjacency within and between the vertex sets.
    It sends an edge from a copy of 0 to vertex 6 to a nonedge.
    [Starting witness](../D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.lean)

## ASSUMED-UNVERIFIED

The issue's
literature check found no explicit settlement in its recorded sources.
Priority beyond that search remains unverified.
[Version record](https://arxiv.org/abs/1604.03839) · [Indexed citations](https://openalex.org/W2340688639) · [Symmetry survey](https://doi.org/10.7151/dmgt.2666)
