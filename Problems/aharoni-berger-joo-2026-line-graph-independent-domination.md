---
slug: aharoni-berger-joo-2026-line-graph-independent-domination
bibkey: aharonibergerjoo2026matchability
doi: 10.48550/arXiv.2609.07161
url: https://arxiv.org/abs/2609.07161v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/DominatingSetAverage.dominating_map_iff
---

# Aharoni–Berger–Joó Conjecture 4.8

## Problem

> **Conjecture 4.8.** In any multigraph $G$ apart from $C_5$, $\gamma_i^i(L(G))\geq\frac{|E(G)|}{\Delta_2(G)}$.

Here $\Delta_2(G)=\max_{xy\in E(G)}(\deg_G(x)+\deg_G(y))$. Item (4)
defines $\gamma_i^i(H)$ as the maximum, over independent sets $I$, of the
minimum size of an independent set $S$ satisfying $I\subseteq N_H(S)\cup S$.
[Conjecture 4.8, p. 7](https://arxiv.org/pdf/2609.07161v1#page=7) ·
[Definitions, p. 3](https://arxiv.org/pdf/2609.07161v1#page=3) ·
[Preregistration #45530](https://github.com/the-omega-institute/trureturing/issues/45530)

## Motivation

Theorem 4.7 gives the same degree-sum lower bound for $\eta(\mathcal M(G))$.
Theorem 2.3(b) gives $\eta(\mathcal I(H))\ge\gamma_i^i(H)$. These give
two lower bounds for the connectivity when $H=L(G)$ and leave their relative
size undetermined. The frozen theorem `dominating_map_iff` records
isomorphism invariance for ordinary closed-neighborhood domination in a
simple graph. Here the closed neighborhood acts on an independent target
in the line graph. [Theorems 2.3 and 4.7](https://arxiv.org/pdf/2609.07161v1) ·
[Frozen motivation](../D5/S3/Combinatorics/Graph/DominatingSetAverage.lean)

## Gap

| Source clause | Lean counterpart |
| --- | --- |
| Multigraph and $\lvert E(G)\rvert$ | Finite vertex labels and finite edge-occurrence labels with two distinct endpoints per edge. Repeated unordered endpoint pairs are allowed. The edge count counts occurrences. |
| Apart from $C_5$ | An incidence isomorphism must biject both vertex and edge labels and preserve incidence in both directions. `c5` has vertices and edges indexed by $\mathbb Z/5\mathbb Z$ with edge $j$ joining $j$ to $j+1$. The exception is the whole graph up to isomorphism. |
| $\Delta_2(G)$ | Degree counts incident occurrences and the finite supremum runs over all edge occurrences. With an edge present, each endpoint of that edge has degree at least one, so the supremum is at least two. |
| Independent $I$ and independent $S$ | Each is a finite set of pairwise disjoint occurrences, corresponding to independent vertices of $L(G)$. Parallel occurrences are distinct and adjacent in $L(G)$. |
| $I\subseteq N(S)\cup S$ | Every edge of $I$ meets an edge of $S$, including itself if it lies in $S$. The condition permits edges of $S$ anywhere in $G$. |
| Maximum, then minimum | Some matching $I$ must satisfy $\lvert E(G)\rvert\le\lvert S\rvert\Delta_2(G)$ for every matching $S$ dominating $I$. The empty set supplies an outer candidate and each $I$ dominates itself. Finiteness gives attained extrema, and the positive denominator permits multiplication. |

The literal conjecture uses “any multigraph,” and its degree quotient has
no convention for an edgeless graph. The formal domain uses a finite
edge-nonempty loopless multigraph. The paper treats hyperedges as sets
with multiplicity and counts occurrences containing an endpoint, while
the conjecture does not explicitly state a loop convention. On the
witness, the conventions allowing or excluding loops give identical
incidences, degrees, line graph and exception test. The witness also
satisfies connectedness and has no five-cycle component. [Introduction and §4.1](https://arxiv.org/pdf/2609.07161v1)

## Route

Use $G=K_{2,3}$ with left vertices $a,b$ and right vertices $1,2,3$.
An empty target uses an empty dominator. A singleton uses itself. With
two target edges $ai,bj$, disjointness gives $i\ne j$ and the edge $aj$
meets both. Distinct target edges use distinct left vertices, so these
cases exhaust the matchings.

## Falsifier

The graph has six edge occurrences to the five of $C_5$. Every edge has
endpoint degrees $3$ and $2$. Each matching admits a dominating matching
of size at most one, so the conjecture's required lower bound would give
$6\le 1\cdot 5$. A singleton target requires a nonempty dominator, giving
the exact value $\gamma_i^i(L(K_{2,3}))=1$ by the source definition.

## Evidence

The Lean owner proves the closed statement `result : ¬ claim`.
Its axiom closure is `propext`, `Classical.choice` and `Quot.sound`.
The proof constructs the dominating matching and gives the upper bound
needed for the strict reverse inequality. [Lean owner](../D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.lean) ·
[Literature note](../Library/GraphMatchings/aharonibergerjoo2026matchability.md)

## Triage

Tier 1. The literal v1 bound is refuted by a connected simple graph.

### What the settlement shows

One edge outside a target can dominate two disjoint target edges by meeting
one endpoint of each. This makes the independent-target parameter on the
line graph too small to inherit the degree-sum bound on connectivity.

### Published comparisons

Aharoni, Alon and Berger's line-graph connectivity bound, quoted as
Theorem 4.6, has denominator $\Delta(L(G))+2$ for simple $G$. This
denominator is five on $K_{2,3}$, since each edge meets three other
edges. The matching complex of $K_{2,3}$ is a six-cycle, since
disjoint pairs form $K_{3,3}$ with a perfect matching removed. Its
connectivity parameter is two, consistent with the published bound.
Berger's multigraph extension is credited as unpublished in reference
[8]. [Aharoni–Alon–Berger, 2016](https://doi.org/10.1002/jgt.22004) ·
[Theorems 4.6–4.7 and reference [8]](https://arxiv.org/pdf/2609.07161v1)

Caro, Lauri and Zarb use the minimum size of an independent dominating
set of the entire line graph. It equals the minimum size of a maximal
matching of the original graph and is two for $K_{2,3}$. In Conjecture
4.8 the target is an independent subset and can be dominated by one
edge. Hon et al. and Aharoni–Gorelik use the independent-target
maximum with unrestricted inner dominators. In this witness the
singleton dominators are already independent, so the unrestricted
variant also has value one. [Caro–Lauri–Zarb, 2022](https://doi.org/10.1016/j.disc.2022.112920) ·
[Caro–Lauri–Zarb §2, proof of Theorem 2.3, items 14–15, p. 7](https://arxiv.org/pdf/2105.02496v3#page=7) ·
[Hon et al., Definition 1](https://arxiv.org/abs/1304.6450v1) ·
[Aharoni–Gorelik, §1](https://arxiv.org/abs/1709.09889v1)

## ASSUMED-UNVERIFIED

The versioned text and preregistration identify the conjecture and its
parameters. The checked journal articles and preprints address related
parameters. Priority for the explicit counterexample, and any intended
reformulation of the conjecture, remain unverified.
