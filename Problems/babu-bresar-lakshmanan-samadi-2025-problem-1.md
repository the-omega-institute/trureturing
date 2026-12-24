---
slug: babu-bresar-lakshmanan-samadi-2025-problem-1
bibkey: babu2025distance
doi: 10.48550/arXiv.2510.10284
url: https://arxiv.org/abs/2510.10284v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation
  - D5/S3/Combinatorics/Graph/Eccentric/SubgraphCoreBlock
---

# Babu et al. Problem 1 on block graphs

## Problem

> Problem 1. Characterize the block graphs G with χµ2(G) = θ(G).
>
> If the above problem is too difficult, its restriction to trees could also give an interesting characterization.

For every finite simple undirected block graph let $A(G)$ be the cut
vertices and $N(S)=\bigcup_{z\in S}N_G(z)$ be the union of open
neighborhoods. Let $\alpha$ denote the independence number. Then

$$
\chi_{\mu_2}(G)=\min_{S\subseteq A(G)}\left(|S|+\alpha(G[V(G)\setminus N(S)])\right).
$$

In particular, $\chi_{\mu_2}(G)=\theta(G)$ exactly when
$\alpha(G)\le |S|+\alpha(G[V(G)\setminus N(S)])$ for every $S\subseteq A(G)$.
[Problem 1, §8, p. 17](https://arxiv.org/pdf/2510.10284v1#page=17) ·
[Preregistration #45780](https://github.com/the-omega-institute/trureturing/issues/45780)

## Motivation

The frozen Problem 2 result uses the source's exact coloring number.
The native block API supplies maximal connected no-cut subgraphs.
The chordal elimination theorem supplies simplicial vertices in every
nonempty finite induced subset. [Problem 2 model](../D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.lean) ·
[Native blocks](../D5/S3/Combinatorics/Graph/Eccentric/SubgraphCoreBlock.lean)

## Gap

| Source clause | Lean counterpart |
| --- | --- |
| Finite simple undirected graph | `SimpleGraph V`, `Fintype V` and `DecidableEq V`. |
| Every block is a clique | `BlockGraph G` requires `B.coe = ⊤` for every `NativeBlock B`. `NoCut` is connectedness and preconnectedness of every vertex deletion. |
| Literal 2DMV | `Visible G S` and all pair distances at most two. A witness exists in the original host, even for disconnected graphs. The exact pair test is adjacency or a two-edge walk with the middle outside the class. |
| Minimum partition into such classes | The shared `DistanceTwoColoring.chi G` minimizes the finite palette size. Empty fibers can be discarded. |
| Clique cover | `theta G` minimizes finite palette size with each fiber a clique. |
| Cut vertex | `CutVertex G z` requires two vertices other than z that were connected and for which every connecting walk meets z. Equivalently the two vertices become unreachable in the induced deletion. |
| Union of open neighborhoods | `remaining G S` consists of vertices with no neighbor in S. A center can remain if it has no neighbor in S. |
| Minimum and characterization | `result` equates `chi G` with the natural infimum of the nonempty costs and proves the stated iff with `theta G`. |

The block definition applies componentwise. An isolated vertex forms a
singleton block and is never a cut vertex. The empty graph has no blocks
and all three invariants vanish. [Definitions, §§1–2](https://arxiv.org/pdf/2510.10284v1#page=3) ·
[Blocks, §7](https://arxiv.org/pdf/2510.10284v1#page=15)

## Route

Every cycle lies in a maximal native block because its support remains
connected after deleting one vertex. Thus its support is a clique.
If two distinct nonadjacent neighbors x and y of z had a path avoiding z,
it would form a simple cycle with x-z-y, contradicting nonadjacency.
A nonclique 2DMV class contains such a pair with z outside the class.
Any class member nonadjacent to z would give walks of length at most
two from each endpoint to that member avoiding z, a contradiction.
Consequently every class is a clique or contained in an open
neighborhood of a cut vertex.

Every clique and every subset of an open neighborhood is a 2DMV class.
Because these predicates are hereditary, choose one containing class
for each vertex of a cover to obtain a partition with no more classes.
The cycle-clique property implies chordality, and greedy simplicial
elimination of each closed current neighborhood produces a cover by
cliques and an independent set with matching cardinalities. This
works on every finite induced vertex set. An independent set meets
each clique in at most one vertex, proving optimality of both witnesses.

For each choice of S, the neighborhoods of its centers and an optimal
residual clique cover give the corresponding upper bound. Conversely,
choose a cut center for every nonclique class in an optimal visibility
cover. Repeated centers cost only once. Every remaining vertex is in
a clique class, so the chosen center count plus the residual clique
minimum is at most the original optimum. Substituting induced
independence gives the formula. The empty S gives the ordinary clique
partition bound, hence the equality criterion.

## Falsifier

A block graph with a nonclique 2DMV class lacking any cut-vertex
neighborhood center, or with a differing exact minimum, defeats the
route. Finite enumeration over all labelled graphs on zero through six
vertices checked the class and cover route through direct partition
minima. Among 33,868 graphs, 8,368 are block graphs and 4,913 satisfy
equality. The diagnostic also checked the induced clique-cover duality
and 49,493 component-root dynamic-program instances.

## Evidence

The universal Lean proof supplies the minimum and equivalence,
using the reused finite coloring and pair-witness model, native
blocks, chordal elimination, standard open neighborhoods and Mathlib
independence numbers. The equality follows from the actual
minimum formula. Its hypotheses include disconnected and empty
vertex types. [Lean source](../D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem1.lean) ·
[Literature note](../Library/GraphInvariants/babu2025distance.md)

## Triage

Tier 1. This resolves the named proof-type question in the checked
preprint, with an exact formula on arbitrary finite block graphs.

### Mathematical algorithm

The full maximal cliques and full open neighborhoods suffice for a
minimum visibility cover. A non-cut center has a clique neighborhood,
so allowing all centers preserves the optimum. Distinct blocks meet
in at most one vertex. A cycle of distinct blocks and intersection
vertices would produce a larger no-cut connected subgraph, by deleting
any one vertex and keeping the remaining chain of intersections.
Thus the vertex–block incidence graph is a forest. Root each component
at an original vertex, including singleton blocks for isolated vertices.

For a vertex v, let m(v) be the minimum number of sets indexed by
vertices or blocks in its subtree covering all strict descendant
vertices. Let T(v), R(v), J(v) record existence of a minimum plan
respectively selecting center v, covering v, or doing both in the
same plan. For each child block B with child vertices u, let
F(B) mean at least two children have T or some child has J.
Let E(B) mean F(B) or all children have R.
Two selected child centers cover each other and all child roots.
A single selected child center needs internal coverage of itself.
Without selected child centers all child roots need internal coverage.

Let k count child blocks failing E, h be the disjunction of their
F flags over all child blocks, and l be the disjunction of the child T
flags over all child vertices. Excluding center v costs the sum of
child costs plus k. Each failing child block needs one extra set,
and its clique suffices. Selecting v costs the sum plus one and
covers every child root. This gives

$$
\begin{aligned}
T(v)&=[k\ge1],\quad J(v)=T(v)\land l,\\
R(v)&=([k=0]\land h)\lor[k=1]\lor J(v),\\
m(v)&=\sum_B\sum_{u\in B\setminus\{v\}}m(u)+T(v).
\end{aligned}
$$

The joint flag preserves simultaneous coverage under ties. A
leaf has zero cost and all flags false. At a component root r, add
one incident clique if R(r) is false, so the optimum is
$m(r)+1-R(r)$. Sum these costs over the components. The empty sum
is zero. The incidence forest has size $O(|V|+|E|)$. Every block
and incidence edge is visited a constant number of times. Standard
DFS block decomposition also takes linear time for adjacency lists.
Simplicial elimination in the incidence postorder and marking deleted
neighbors computes the independence number within the same bound.

This algorithm and its asymptotic bound are mathematical results
with finite computational corroboration. The Lean theorem establishes
the universal minimum and equality criterion.

### Published comparisons

The source's Lemma 6 treats girth at least seven, and Theorem 18
addresses equality between distance-(diameter minus one) and
unrestricted mutual-visibility coloring. Ordinary mutual-visibility
coloring and outer, dual and total variants use different class
conditions. [Source](https://arxiv.org/pdf/2510.10284v1) ·
[Ordinary MV coloring](https://arxiv.org/abs/2512.12251) ·
[Other variants, §4](https://arxiv.org/abs/2609.31427)

## ASSUMED-UNVERIFIED

The source text is arXiv:2510.10284v1. The journal DOI
10.2989/16073606.2026.2717535 has online publication metadata dated
31 August 2026. Full journal text and worldwide publication
priority remain unverified. The bounded arXiv, Crossref and repository
search found no matching Problem 1 settlement. Citation searches
through Semantic Scholar and OpenAlex were rate-limited.
