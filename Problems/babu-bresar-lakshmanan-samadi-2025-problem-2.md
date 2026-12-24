---
slug: babu-bresar-lakshmanan-samadi-2025-problem-2
bibkey: babu2025distance
doi: 10.48550/arXiv.2510.10284
url: https://arxiv.org/abs/2510.10284v1
triage: theorem
motivation_gids:
  - D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination
---

# Babu et al. Problem 2 on Cartesian products

## Problem

“Problem 2. Is it true that for every two connected graphs \(G\) and \(H\),
\[
\chi_{\mu_2}(G \square H) \geq
\max\{\chi_{\mu_2}(G)\gamma(H),\chi_{\mu_2}(H)\gamma(G)\}?
\]”
Lean quantifies over finite connected simple undirected graphs.
A finite counterexample suffices for the universal question.
[Problem 2, §8, p. 17](https://arxiv.org/pdf/2510.10284v1#page=17)

| Source clause | Lean counterpart |
| --- | --- |
| Simple undirected graphs | Symmetric, irreflexive adjacency. |
| Connected factors | Each factor satisfies SimpleGraph.Connected. |
| Distance-two mutual visibility | Each pair in a color fiber admits an original-host geodesic of length at most two whose internal vertices lie outside the fiber. |
| Minimum number of parts | Minimize over maps to a finite palette. Discard empty fibers to obtain a partition and label the parts to obtain a map. |
| Ordinary domination | A vertex lies in the chosen set or has a neighbor in it. Minimize the size of that set. |
| Cartesian product | The vertex set is a product, with equality in one coordinate and adjacency in the other. |

[Coloring, §1](https://arxiv.org/pdf/2510.10284v1#page=2) ·
[Graph conventions, §1.1](https://arxiv.org/pdf/2510.10284v1#page=3)

## Motivation

Theorem 15 uses 2-packing numbers. Problem 2 asks if replacing them
by ordinary domination gives a lower bound of the same form. The
frozen graph-cover module supplies the ordinary domination invariant
and its finite minimizing set. [Theorem 15](https://arxiv.org/pdf/2510.10284v1#page=13) ·
[Graph cover and domination](../D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination.lean)

## Gap

A refutation needs connected factors, a certified product coloring
and enough lower bounds on the factor invariants to violate the
inequality. An exact product minimum additionally requires a bound
on the size of every admissible color class.

## Route

Take the three-vertex path and the Heawood graph. Label the two sides
of the latter by residues modulo seven. Join point \(i\) to line
\(j\) exactly when \(i-j\) belongs to \(\{0,1,3\}\) modulo seven.
This gives the cyclic incidence model of the Fano plane. Give each
of the six layer-side pairs its own color. An edge or a differently
colored common neighbor certifies the required geodesic.

Label a point \(i\) in layer \(t\) by \(i+2t\) and a line \(j\)
there by \(j+4+2t\) modulo seven. Distinct equally labeled vertices
have no walk of length one or two between them. Each color class
injects into seven labels. The 42 vertices require at least six colors.

## Falsifier

Both factors have distance-two mutual-visibility chromatic number
\(2\). Their ordinary domination numbers are \(1\) and \(4\),
respectively. Their Cartesian product has distance-two
mutual-visibility chromatic number \(6\). The proposed inequality
at this pair reads \(8\leq6\).

## Evidence

Lean proves connectedness of the factors, their stated invariant values,
the exact product minimum and the negation of the universal claim.
The finite certificates use kernel reduction.
[Lean source](../D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.lean) ·
[Literature note](../Library/GraphInvariants/babu2025distance.md)

## Triage

Tier 1. This is a finite counterexample to a named question in the
final section of the 2025 preprint.

### What the settlement shows

| Status | Conclusion |
| --- | --- |
| Proved in Lean | The domination bound fails by two on this 42-vertex product. Seven labels limit each color class to at most seven vertices. |
| Proved in Lean | Closed neighborhoods on the incidence factor have four vertices each. At least four are needed to dominate it. |
| Literature | Theorem 15 uses separated representatives to force disjoint color palettes. Ordinary domination allows representatives with overlapping closed neighborhoods and also permits distances one or two. The 2-packing bound still applies. |
| Open here | The smallest counterexample order and the conditions under which domination gives the proposed bound. |

## ASSUMED-UNVERIFIED

The journal text and external priority for the counterexample remain
unverified. The source locator refers to the checked arXiv version.
[Literature note](../Library/GraphInvariants/babu2025distance.md)
