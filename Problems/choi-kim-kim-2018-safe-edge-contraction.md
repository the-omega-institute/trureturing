---
slug: choi-kim-kim-2018-safe-edge-contraction
bibkey: choikimkim2019operations
doi: 10.1007/s10878-018-0358-7
url: https://arxiv.org/abs/1810.11620v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ErdosGyarfasBridgeContraction
  - D5/S3/Combinatorics/Graph/Walks/GallaiRoy.IsDirectedPath
---

# Choi–Kim–Kim Question 6.1

## Problem

> Question 6.1. Given a non-empty semi-transitively orientable graph G, is there an edge e where
> the graph obtained from G by contracting e is also semi-transitively orientable?

[arXiv:1810.11620v1, §6, p. 14](https://arxiv.org/pdf/1810.11620v1#page=14).

Use finite simple graphs with at least one edge, excluding the vacuous obstruction from edgeless graphs. An orientation assigns one direction to each edge and is semi-transitive if it is acyclic and every directed path on at least four distinct vertices with an arc from its first to its last vertex has every forward arc between its vertices. Simple contraction identifies the two adjacent endpoints, removes loops, and coalesces duplicate edges.

## Motivation

The source proves preservation by vertex deletion and gives examples of failure along sequences of contractions. Its stronger existential question asks whether there is always a single safe edge. The frozen simple contraction representation and directed-path predicate give the graph and path interfaces needed for the exact question.

## Gap

For every such graph admitting a semi-transitive orientation, must some edge contraction admit a semi-transitive orientation? The contraction is allowed a fresh orientation. The original orientation has no degree constraint, and all finite vertex types in Lean's `Type` universe are quantified over.

## Route

Use the categorical product of three triangles, with vertex set $\{0,1,2\}^3$ and adjacency requiring all three coordinates to differ. Orient the edges by increasing first coordinate. Every directed path has at most three vertices, so this orientation is acyclic and has no shortcut. Independent permutations of each coordinate's three symbols send the ordered endpoints $000,111$ to any ordered adjacent pair and preserve adjacency.

After contracting $000$ and $111$, the merged vertex and the five vertices $200,022,211,002,121$ induce the six-vertex wheel $W_5=K_1\vee C_5$. The five rim vertices occur in cyclic order. They are adjacent in the original graph to endpoints $111,111,000,111,000$, respectively. The induced wheel transports to every edge contraction.

## Falsifier

Each of the $2^{10}$ orientations of the wheel has a directed triangle, a directed rim cycle, or a directed four-vertex path with a closing forward arc and a missing diagonal. Restricting any semi-transitive orientation of a contraction to its induced wheel would preserve acyclicity and the path completion condition. This is impossible, giving a 27-vertex counterexample with 108 edges.

## Evidence

The public definition and theorem are
`D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.claim`
and
`D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.result`.
The theorem proves the literal negation of the claim. It uses exact-one-direction orientations and proves adjacency and symmetry transport of the induced wheel. Its finite orientation check uses Lean kernel reduction. [Lean proof](../D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.lean) · [Preregistration #45623](https://github.com/the-omega-institute/trureturing/issues/45623)

## Triage

Theorem 1.1 of the source requires each open neighborhood to induce a comparability graph. The wheel's hub neighborhood is an odd cycle, which is incompatible with a transitive orientation. Theorem 1.2 explicitly identifies the six-vertex obstruction, and Proposition 1.5 gives heredity. These published facts also give the wheel obstruction once the induced wheel is constructed. The Lean proof checks the obstruction directly.

Kitaev's survey §7.2 discusses failure of preservation under contraction. Dwary–Krishna Theorem 6 gives a lexicographic-product characterization. Hefty–Horn–Muir–Owens Theorem 6 gives non-semi-transitively orientable graphs of prescribed girth, implying affirmative answers to adjacent Questions 6.2 and 6.3 by taking girth at least seven. [Survey](https://arxiv.org/pdf/1705.05924v1#page=25) · [Lexicographic products](https://arxiv.org/pdf/2412.17648v1) · [Prescribed girth](https://doi.org/10.37236/12806)

## ASSUMED-UNVERIFIED

The exact question was checked in arXiv v1. The subscription journal's wording and numbering remain unverified. The preregistration's inspected citing papers, bibliographic searches, and arXiv term searches yielded no settlement of Question 6.1. The complete OpenAlex citing-work query was rate-limited, so absolute publication priority remains unverified. [Literature search and bounds](https://github.com/the-omega-institute/trureturing/issues/45623)
