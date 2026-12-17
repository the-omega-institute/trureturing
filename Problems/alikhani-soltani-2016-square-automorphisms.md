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

Both clauses admit the same seven-vertex counterexample.

## ASSUMED-UNVERIFIED

The issue's
literature check found no explicit settlement in its recorded sources.
Priority beyond that search remains unverified.
[Version record](https://arxiv.org/abs/1604.03839) · [Indexed citations](https://openalex.org/W2340688639) · [Symmetry survey](https://doi.org/10.7151/dmgt.2666)
