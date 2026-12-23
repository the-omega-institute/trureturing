---
slug: chuet-split-graphs-balanced-double-star-domatic
bibkey: chuet2026domatic
doi: 10.48550/arXiv.2606.02030
url: https://arxiv.org/abs/2606.02030v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.doubleStar
---

# Domatic bounds for split graphs excluding a balanced double star

## Problem

Chuet et al., §8.3, p. 19, ask in Problem 3, “Is $\operatorname{Forb}(S_{r,r})\cap\mathcal S$ DOM-bounded?”
Here $r\ge1$ is fixed, $S_{r,r}$ has two adjacent centers with $r$ pendant leaves at each center,
and exclusion is by induced subgraph. A split graph has a vertex partition $V=C\sqcup I$ with
$C$ a clique and $I$ independent. The graphs are finite, simple, and nonempty in the minimum-degree
statement. [Pinned problem](https://arxiv.org/pdf/2606.02030v1#page=19)

## Motivation

DOM-boundedness asks for a positive unbounded function of minimum degree that lower-bounds
the domatic number of every graph in the class. A domatic $k$-coloring places each of its
$k$ colors in every closed neighborhood. Every minimum degree occurs in this class, since
the clique on $\delta+1$ vertices belongs to it for each $\delta\ge0$.
[Source definitions](https://arxiv.org/pdf/2606.02030v1#page=1)

## Gap

Theorem 6 settles $r=1$, the cograph case.
The bounded-domatic obstruction for unrestricted split graphs comes from completing
one side of Theorem 12's bipartite construction to a clique. [§3, Remark 1, p. 6](https://arxiv.org/pdf/2606.02030v1#page=6)

Theorem 19 supplies a general hypergraph polychromatic bound. The remaining question
is how the induced double-star hypothesis controls the color requirements
simultaneously for arbitrary fixed $r$.
[Theorems 6 and 19](https://arxiv.org/html/2606.02030v1)

## Route

Let $k\ge1$ and assume $k-1\le\delta$ and $r(k-1)\le\delta+1$.
For $k=1$, give every vertex one color. If $I$ is empty, the clique has
$\delta+1$ vertices, and every closed neighborhood is the whole clique.

Otherwise put $t=k-1>0$ and $A(c)=N_G(c)\cap I$ for $c\in C$. A clique vertex
is eligible if it has a neighbor in $I$. An independent vertex has at least
$t$ neighbors in $C$, so there are at least $t$ eligible vertices. Choose
$a_1,\ldots,a_t$ as the top $k-1$ eligible clique vertices by $|A(c)|$,
breaking ties arbitrarily, and assign $a_j$ color $j$.

For an unchosen $b\in C$ with an independent neighbor, $|A(b)|\le |A(a_j)|$ implies
$|A(b)\setminus A(a_j)|\le |A(a_j)\setminus A(b)|$. If the smaller difference had
at least $r$ vertices, selecting $r$ from each difference would give an induced
$S_{r,r}$. The centers form an edge, all leaves lie in the independent set,
and the opposing differences exclude cross edges. Hence $|A(b)\setminus A(a_j)|\le r-1$.

For every $x\in I$ missing color $j$ from the chosen vertices, let
$L_{x,j}=N_G(x)\setminus\{a_1,\ldots,a_t\}$. Since $x$ misses $a_j$, deletion
removes at most $t-1$ neighbors. Each list has at least $\delta-t+1$ elements,
which is at least $D=\max\{1,t(r-1)\}$ by the two degree inequalities.
A candidate $b$ occurs for color $j$ only at vertices of $A(b)\setminus A(a_j)$,
and thus occurs in at most $t(r-1)\le D$ lists in total. Every subfamily of
indexed lists therefore has at least $D$ incidences per list and at most $D$
incidences per candidate in its union. Hall's theorem gives distinct
representatives, including when some lists coincide or there are no demands.
Give each representative its prescribed color and give every other unassigned
vertex color $k$. [Hall's theorem](https://doi.org/10.1112/jlms/s1-10.37.26)

Each independent vertex sees color $k$ at itself and all earlier colors through
the chosen vertices or representatives. Each clique vertex sees the chosen
vertices in its closed neighborhood. A clique vertex with an independent
neighbor sees color $k$ there. A clique vertex without an independent neighbor
could be neither chosen nor matched and has color $k$ itself.

## Falsifier

A nonempty finite split graph and positive $r,k$ satisfying the induced
exclusion and both degree inequalities, but admitting no domatic $k$-coloring,
would refute the quantitative statement.

## Evidence

The Lean proof uses Mathlib's `SimpleGraph.Embedding` to preserve adjacency
and nonadjacency, `minDegree` for $\delta$, and membership in
`insert v (G.neighborFinset v)` for the closed neighborhood of $v$.
For fixed $r\ge1$ the explicit binding function is
`min (δ + 1) ((δ + 1) / r + 1)`, with natural-number division. It is
positive at every input, and for every target $k$ the bound is at least $k$
at every $\delta\ge kr$. The degree theorem applies at the resulting palette size.
[Statement and scope in #45341](https://github.com/the-omega-institute/trureturing/issues/45341)

## Triage

### What the settlement shows

**Proved** (`D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.result`).
The forbidden induced double star limits each unchosen candidate's incidence
with missing colors after the top clique vertices are assigned. One Hall matching
then supplies all remaining witnesses. This settles Problem 3 and gives a
linear lower bound for each fixed $r$. At $r=1$ the bound is $\delta+1$,
the standard upper bound from a minimum-degree vertex. For $r\ge2$ the
displayed function equals $1+\lfloor(\delta+1)/r\rfloor$.

**Open here.** Sharpness for $r\ge2$ and extension beyond split graphs.
The argument for Problem 3 uses the clique to see every chosen color and the
independent side to make the double star induced.
[Problem 3 in the broader question on forbidden induced graphs](https://arxiv.org/pdf/2606.02030v1#page=19)

## ASSUMED-UNVERIFIED

The preregistration's literature screen found no separate proof for all $r$
among the sources checked. Citation API rate limits bound that screen.
External priority remains unverified. [Preregistration #45341](https://github.com/the-omega-institute/trureturing/issues/45341)
