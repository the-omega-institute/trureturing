---
slug: knor-skrekovski-tepeh-2023-apex-wiener
bibkey: knorskrekovskitepeh2023wiener
doi: 10.48550/arXiv.2303.11405
url: https://arxiv.org/pdf/2303.11405v1#page=25
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Bound.wiener_ge_2496_of_diam_ge_seven
---

# Wiener maximizers at fixed apex index

## Problem

For every ℓ ≥ 3 and n ≥ ℓ + 1, take a connected simple graph G of order n
whose minimum number of vertex deletions leaving an induced tree is ℓ.
Suppose every connected simple graph H of order n and exact apex index ℓ
satisfies W(H) ≤ W(G), where W sums shortest-path distances over unordered
distinct vertex pairs. Must G be isomorphic to the balanced dumbbell with
two disjoint cliques of orders ⌈ℓ/2⌉ and ⌊ℓ/2⌋ attached to the ends of a
disjoint path on n − ℓ vertices?
[Conjecture 67](https://arxiv.org/pdf/2303.11405v1#page=25) · [Issue #45151](https://github.com/the-omega-institute/trureturing/issues/45151)

## Motivation

The conjecture proposes a single isomorphism type for all maximizers when
the graph order and the minimum deletion number are fixed.
The frozen order-40 bound gives a related example of how structural
constraints control the Wiener index. It gives a lower bound of 2496
for cubic graphs on forty vertices with diameter at least seven.

## Gap

A refutation must supply a graph in the stipulated class, compare it with
every graph in that class, and rule out isomorphism with the specified
dumbbell.

## Route

At (n, ℓ) = (9, 6), glue two copies of K₅ at one vertex. The center and
one vertex from each side induce a three-vertex path. Deleting the center
disconnects surviving vertices on opposite sides. With the center
retained, any four survivors include a triangle. These facts give exact
apex index six. The witness has Wiener index 20 + 2 · 16 = 52 and 20
edges, while D₃(3,3) has 10 edges.

Every competitor excludes induced four-vertex paths and claws. A
maximum-cardinality disconnected induced vertex set and its complement
form a complete join. A common neighbor across the join makes each
part's induced complement triangle-free. Mantel's bound gives at most
⌊s²/4⌋ + ⌊(9 − s)²/4⌋ ≤ 16 complement edges for 1 ≤ s ≤ 8.
Every nonedge has distance two, so W ≤ 36 + 16.

## Falsifier

A connected nine-vertex graph of exact apex index six with W > 52 would
invalidate the global comparison. An induced tree on four or more
vertices in the witness would invalidate the minimum-deletion count.

## Triage

The target is Conjecture 67 as stated, including its exact apex index
and full comparator class. The journal version uses the same statement
under Conjecture 9.3.
[Journal version](https://amc-journal.eu/index.php/amc/article/download/3077/2063#page=23)

## Evidence

The Lean theorem `D5/S3/Combinatorics/Graph/Distances/ApexWienerRefutation.result` refutes the full claim.
The witness has exact apex index six and W = 52. The native upper bound
establishes maximality over the entire nine-vertex comparator class.
The difference in edge counts rules out the required isomorphism.

## ASSUMED-UNVERIFIED

The maximizing isomorphism types at parameter pairs other than
$(n, \ell) = (9, 6)$ are outside the scope of this refutation.
