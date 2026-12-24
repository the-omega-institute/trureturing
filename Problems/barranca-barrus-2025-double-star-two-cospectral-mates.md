---
slug: barranca-barrus-2025-double-star-two-cospectral-mates
bibkey: barrancabarrus2025doublestars
doi: null
url: https://arxiv.org/pdf/2506.06934v1#page=10
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.result
---

# The double star with four and thirty-four leaves has at most one cospectral mate

## Problem

Emily Barranca and Michael D. Barrus, *A characterization of all graphs
cospectral to the double star P2(1,n)*, arXiv:2506.06934v1, page 10,
Section 4, conjecture that P2(4,k) has multiple nonisomorphic cospectral
mates for every integer k greater than two.

The [source note](../Library/AdjacencyProduct/barrancabarrus2025doublestars.md)
records the fixed edition. The [formalization issue](https://github.com/the-omega-institute/trureturing/issues/46510)
and [Lean4Human target](https://lean4human.org/en/problems/L4H-20261222-172203-FEBA-DoubleStarFourLeavesTwoCospectralMates)
give the exact claim.

| Source clause | Lean counterpart |
| --- | --- |
| Every integer k greater than two | Natural number k satisfying 2 < k |
| Double star with four leaves at one centre and k at the other | `doubleStar 4 k` on `Fin (4 + k + 2)` |
| Two cospectral mates | Existential graphs G and H, with equal adjacency characteristic polynomials to the double star |
| Both are mates of the original and not isomorphic to each other | Three empty graph-isomorphism types |
| Refutation | `Refutation.result : ¬ Refutation.claim` |

## Motivation

The adjacency spectrum can identify a graph's isomorphism class or leave multiple distinct classes. The conjecture predicts multiple other classes uniformly for this double-star family.

## Gap

To refute the universal claim it suffices to find one allowed parameter with at most one other cospectral isomorphism class.

## Route

Take k equal to thirty-four. The real adjacency matrix of this double
star has rank at most four. Its second and fourth traces are 78 and
2498. Since its graph is bipartite, all odd closed-walk traces vanish.
All these invariants hold for any cospectral graph, forcing a proper
binary coloring by the absence of odd closed walks.

The biadjacency matrix of such a graph has every three-by-three minor
zero. Selecting nonzero pivot minors and inspecting the remaining rows
and columns reduces a nonzero such matrix to four templates, with
unused isolated vertices permitted. The templates are a single edge,
two disjoint edges, a four-vertex path and a five-vertex path.

For the four-vertex path let the positive class sizes be a, b, c and d.
Then ab + bc + cd = 39, abcd = 136, and the sum of the sizes is at
most 40. The only possibilities are (4,1,1,34) and its reversal.
Two disjoint edges are impossible since ab + cd = 39 and abcd = 136
have no positive integer solution. The single-edge template has zero
minor mass. For the five-vertex path the equations become
ab + bc + cd + de = 39 and bd(ac + ae + ce) = 136. With the size bound
the only possibilities are (2,1,2,1,33) and its reversal, leaving one
isolated vertex. All integer classifications are checked in Lean.

Graphs having the same template and equal class sizes are isomorphic
by matching the fibers. The four-vertex path form is the original
double star, so all non-original cospectral graphs must share the
five-vertex path form. There is at most one non-original isomorphism
class and hence no pair of the asserted mates. This upper bound alone
suffices for the refutation.

## Falsifier

Two mutually nonisomorphic, non-original graphs with the adjacency characteristic polynomial of the forty-vertex double star would contradict the bound at k = 34.

## Evidence

The [refutation blueprint](../Blueprint/D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.md) links the spectral, rank-two and blow-up arguments to the frozen result.

## Triage

The result refutes the universal conjecture and establishes the at-most-one bound at k = 34.

## ASSUMED-UNVERIFIED

Actual cospectrality of the remaining five-vertex path blow-up is unverified. Other parameters remain outside this classification.
