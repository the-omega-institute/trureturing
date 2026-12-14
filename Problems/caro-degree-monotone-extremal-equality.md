---
slug: caro-degree-monotone-extremal-equality
bibkey: carotuza2026degreemonotone
doi: 10.48550/arXiv.2612.16388
url: https://arxiv.org/abs/2612.16388v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.result
---

# The distinct-part benchmark for degree-monotone paths

## Problem

Caro and Tuza ask in §6(1) whether `g(n,r+1) = f(n,r+1)` holds for every
\(r\ge2\) and \(n\ge\binom{r+1}{2}\). Caro, Lauri, and Zarb conjecture in §5
that `f(n,k) = g(n,k)` for \(n\ge(k-1)(k+2)/2\) in the range \(k\ge3\).
The names of the graph extremum and the distinct-part benchmark are reversed
between the papers. [Caro–Tuza v1, p. 11](https://arxiv.org/pdf/2612.16388v1#page=11)
· [Caro–Lauri–Zarb v1, p. 16](https://arxiv.org/pdf/1405.1812v1#page=16)

The scope and literature screen are recorded in the tier-one preregistration.
[#44035](https://github.com/the-omega-institute/trureturing/issues/44035)

| Source clause | Lean counterpart |
| --- | --- |
| An undirected finite simple graph on \(n\) vertices | `SimpleGraph (Fin n)` labels the vertices without restricting the graph. |
| A simple path with weakly monotone ambient degrees | `Walk.IsPath` gives distinct vertices and `List.IsChain` tests adjacent ambient degrees in either direction. The length of `Walk.support` counts the vertices. |
| Caro–Tuza's graph maximum, with `mp(G) ≤ r` | `IsGreatest` on `graphEdgeCounts n r (fun _ => True)`. |
| Caro–Lauri–Zarb's graph maximum, with `mp(G) < k` | `IsGreatest` on `graphEdgeCounts n (k - 1) SimpleGraph.Connected`, using the connected domain from their introduction. |
| The ordered distinct positive part sizes with sum \(n\) | `ValidParts n r`, with `r = k - 1` in the older formulation. |
| The two benchmark formulas | `totalMinusWithin n` and `StarDecompositions.Finite.edgeCount`, respectively. |
| The universal equalities | `caroTuzaClaim` and `caroLauriZarbClaim` each require a common greatest element of the corresponding edge-count sets at every eligible parameter pair. |
| Negative answers | `result` negates the disjunction of the two universal equalities. |

## Motivation

The benchmark counts all cross-part edges when the distinct class sizes
already force distinct degrees. Deleting a matching can separate degrees
while allowing a closer balance of the original part sizes.

## Gap

Caro and Tuza's Corollary 10 gives an explicit threshold of order \(r^4\)
for equality. Their question asks whether the same equality extends to the
smaller triangular threshold.

## Route

Start with parts of sizes \((3,4,5,6,7,7,8,9)\). In the last three parts
\(A,B,C\), remove \(A_i B_i\) for \(1\le i\le3\), \(A_{i+3}C_i\) for
\(1\le i\le4\), and \(B_{i+3}C_{i+4}\) for \(1\le i\le5\). The matching
covers exactly \(A\cup B\cup C\). The resulting part degrees are 46 through
39 in order. Adjacent vertices have different degrees, so successive degrees
on a weakly monotone path are strictly monotone. At most eight vertices can
occur. Every vertex outside the first part is adjacent to every vertex in the
first part, which also gives connectedness. The degree sum 2048 gives 1024
edges.

The exact tuple recursion uses the average as an upper bound for the first
remaining entry. Induction identifies its members with all admissible tuples.
The 89 tuples have minimum square sum 359, attained by
\((2,3,4,6,7,8,9,10)\), and both benchmark formulas attain 1021. Order 49
exceeds both thresholds, 36 at \(r=8\) and 44 at \(k=9\).

## Falsifier

The certificate requires 49 vertices, connectedness, at most eight vertices
on any simple path with weakly monotone ambient degrees, and more edges than
every admissible distinct-part tuple yields. It must meet both source
thresholds.

## Evidence

`graph_connected`, `degree_eq`, `graph_card_edges`, and `graph_path_bound`
certify the graph. `mem_tuples` provides soundness and completeness for the
recursion. `benchmark_values` evaluates the finite checks in the Lean kernel.
`result` applies the two comparisons at the specified parameter pairs.

## Triage

The two universal equalities fail at order 49. The exact graph extrema and
the largest or full range of exceptional orders remain outside this result.

## ASSUMED-UNVERIFIED

Completeness of the literature search remains unverified. The primary
statements are pinned to the cited arXiv versions.
