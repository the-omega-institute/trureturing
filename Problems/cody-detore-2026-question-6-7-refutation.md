---
slug: cody-detore-2026-question-6-7-refutation
bibkey: codydetore2026metricperfection
doi: 10.48550/arXiv.2601.04351
url: https://arxiv.org/html/2601.04351v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.result
---

# A finite tree that fails bounded-geodesic perfection

## Problem

Brent Cody and Rose Detore ask in
[Question 6.7 (v2)](https://arxiv.org/html/2601.04351v2#S6.Thmtheorem7)
whether all finite trees are $k,d$-perfect for all positive integers $k,d$. Definition 3.1 uses
$1 \leq d$ and $2 \leq k \leq d+1$. For each induced subgraph $H$, the proposed
equality is $\chi^k_d(H)=\lceil\omega^k_d(H)/(k-1)\rceil$, with shortest paths
measured in $H$. The exact source and definitions are in the
[Library note](../Library/GraphInvariants/codydetore2026metricperfection.md).
The problem and counterexample are recorded in
[#36207](https://github.com/the-omega-institute/trureturing/issues/36207#issuecomment-7265507954).

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Every finite tree | A finite vertex type with a simple graph `T` satisfying `T.IsTree` |
| Every induced subgraph | A finite nonempty graph `H` and an embedding preserving and reflecting adjacency |
| All admissible $k,d$ | Natural parameters with $1\leq d$ and $2\leq k\leq d+1$ |
| Bounded shortest paths of $H$ | Native walks of length equal to the endpoint distance and at most $d$ |
| Clique number $\omega^k_d(H)$ | Greatest attainable cardinality of a finite set each of whose $k$-subsets fits in one bounded shortest path |
| Chromatic number $\chi^k_d(H)$ | Least positive palette admitting a coloring with fewer than $k$ distinct vertices of each color on every bounded shortest path |
| The perfection equality | `claim` uses the natural quotient $(\omega+(k-2))/(k-1)$ for the ceiling, and `result` proves `¬ claim` |

The identity embedding makes the entire 17-vertex tree the induced subgraph
in the witness. The hub supplies nonemptiness, so the refutation applies
regardless of the convention for the empty induced subgraph.

## Motivation

The clique bound for the color count is sharp on paths. Question 6.7 asks
whether it stays sharp on every induced subgraph of a tree.

## Gap

The bounded literature screen in #36207 covers both arXiv versions and
related work on metric general position. The
[Mathesis catalog at 8c8bcde8d7d73096ef9b10dc9f91e05980594182](https://github.com/mathesis-papers/catalog/tree/8c8bcde8d7d73096ef9b10dc9f91e05980594182)
contains no matching entry in its works, nodes, both archive indexes, or
repository map. Targeted title, author, arXiv identifier, and counterexample
searches found no equivalent answer in the sources checked. Literature
completeness is `ASSUMED-UNVERIFIED`.

## Route

Join four paths of four edges at one common endpoint. The resulting graph
has 17 vertices and 16 edges. The distance certificate gives both the edge
lower bound and a descending walk toward each target, establishing the
native distances and connectedness. The proof reuses
`shortest_member_dist` to relate membership in a shortest walk to equality
in the distance sum.

At $(k,d)=(4,8)$ the path between two leaves contains nine vertices, so
its support is a clique. Every set of ten vertices meets at least three
arms. Three such vertices and any fourth vertex form a subset that no
geodesic contains. Thus the clique number is nine.

With three colors some color repeats in each arm. Two arms repeat the
same color by the pigeonhole principle. The path between their leaves
then contains four vertices of that color. A smaller palette embeds in
the three-color palette. Coloring by depth modulo four gives a proper
coloring, since every geodesic meets at most two arms and their hub.
Thus the chromatic number is four, while $\lceil 9/(4-1)\rceil=3$.

## Falsifier

The witness would fail if the graph were outside the finite-tree class,
if $(4,8)$ were inadmissible, or if the bounded-geodesic clique number
or least positive palette differed from the claimed extrema. The Lean
proof checks treehood, the admissible parameters, and both extrema on
the same graph.

## Evidence

The [Lean module](../D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.lean)
proves `result : ¬ claim` using the private proofs `tree`, `clique_size`,
and `chromatic_size`. The [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.md)
presents the exact claim and its resolution. The result is the designated
certified-instance refutation. The consumed shortest-walk theorem has a
source registration in the
[Geodesics Reg module](../Reg/D5/S3/Combinatorics/Graph/MutualVisibility/Geodesics.lean).

## Triage

- **Proved.** The finite tree and its $(4,8)$ clique number of nine and
  chromatic number of four give a negative answer to Question 6.7.
- **Open here.** The classification of finite trees and admissible
  parameter pairs for which perfection holds lies beyond this witness.

## ASSUMED-UNVERIFIED

The literature screen is bounded to the sources listed above. Literary priority
remains unverified.
