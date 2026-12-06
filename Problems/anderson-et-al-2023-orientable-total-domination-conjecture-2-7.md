---
slug: anderson-et-al-2023-orientable-total-domination-conjecture-2-7
bibkey: andersonetal2023orientabletotaldomination
doi: 10.48550/arXiv.2311.16307
url: https://arxiv.org/abs/2311.16307v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.result
---

# A vertex deletion refutes Conjecture 2.7 on orientable total domination

## Problem

> Let G be a graph in C and v ∈ V(G) such that G − v ∈ C. Then DOMₜ(G) ≤ DOMₜ(G − v) + 1.

The displayed bound on the upper orientable total domination number is
`DOM_t(G) ≤ DOM_t(G − v) + 1` for every finite simple graph and every vertex
for which both graphs are connected and contain a cycle. The invariant takes
the maximum over valid orientations of the minimum cardinality of a set that
supplies an in-neighbor to every vertex, including each member of the set.
[arXiv:2311.16307v1, §2, p. 7](https://arxiv.org/pdf/2311.16307v1#page=7)

## Motivation

The conjecture asserts a uniform bound of one on the drop under a single
induced vertex deletion. The witness has values five and three, so the drop
is two.

## Gap

The paper's Lemma 2.6 gives the other direction, `DOM_t(G − v) ≤ DOM_t(G)`,
on the conjecture's domain. The conjecture adds an upper bound on the
difference.

## Route

Take the cycles `0,1,2,0` and `0,3,5,4,0` and remove vertex five.
The induced deletion keeps the triangle and leaves three and four attached
to zero. The Lean proof uses reachability from zero and the explicit triangle
to place both graphs in the required class.

Each orientation corresponds to a subset of the seven reference directions.
Every subset of vertices is represented by a finset of the same cardinality.
The proof checks the finite maximum over valid orientations of the minimum
over total dominating sets, then substitutes both exact values into the
universal claim.

## Falsifier

The witness would fail if either graph lacked connectedness or a cycle, the
edge choices failed to represent all and only orientations, or the resulting
values satisfied the proposed inequality.

## Evidence

`D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.result`
is the closed negation. Its proof uses the finite and set-based representations
of total domination, with both finite extrema reduced in the Lean kernel.
The deletion's value of three is also the triangle-with-two-leaves instance
of Proposition 2.3. For the six-vertex value, deleting the square edge
from four to zero leaves a triangle with a pendant path in F1. Restoring that
edge puts the graph in F3, and Blázsik and Nagy give value five.
[Proposition 2.3](https://arxiv.org/pdf/2311.16307v1#page=5) · [Theorem 1.3](https://arxiv.org/pdf/2411.04560v1#page=3)

## Triage

The Lean theorem `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.result`
settles the exact arXiv v1 conjecture by refutation. The two computed upper
orientable total domination numbers are five and three. The source's
Proposition 2.3 and Blázsik–Nagy's Theorem 1.3 independently imply these
values, so the settlement uses a witness whose values follow from published
results.

### What the settlement shows

Orient both cycles cyclically. The vertices one, two, three, four and five
each have a unique in-neighbor. This forces zero, one, three and five into
every total dominating set. Dominating zero also requires two or four.
Deleting five destroys the square and leaves both pendant edges directed
towards their leaves in every valid orientation. The cyclically oriented
triangle then supplies all the in-neighbors required for total domination.
These two behaviors explain the verified drop.

The source proves monotonicity in Lemma 2.6 on the connected cyclic domain.
Lemma 2.10 gives an existential deletion bound for a connected cyclic graph
other than a cycle, allowing the deletion to have several cyclic components
in its proof. Conjecture 2.7 fails for a specified vertex even when its
deletion is connected and unicyclic. These source results do not require
Conjecture 2.7. The sharp universal bound for additional restricted classes
is open here.
[Source, pp. 6–8](https://arxiv.org/pdf/2311.16307v1#page=6)

## ASSUMED-UNVERIFIED

Retention of Conjecture 2.7 in the 2026 journal version is unverified.
[Journal article](https://doi.org/10.1016/j.dam.2025.11.031)
