---
slug: cicerone-2026-kneser-variable-degree-outer
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
---

# Exact outer Kneser visibility on variable-degree fault intervals

## Problem

Let $n,d,k$ be natural numbers with $d\ge4$, $n>6d+24$, and
$L_d\le k<L_{d+1}$, where $L_d=\lfloor dn/2\rfloor-3d$.
Put $m_i=k+1+3d+i$ for $i=0,1,2,3$ and
$b_i=\lfloor(dn+i(d+2))/2\rfloor$ for $i=0,1,2$.
The greatest attainable outer cardinality in $K(n,2)$ is
$\binom n2-m_1$ if $m_1\le b_1$, $\binom n2-m_2$ if
$m_1>b_1$ and $m_2\le b_2$, and $\binom n2-m_3$ otherwise.
Its vertices are two-element ground subsets, adjacent when disjoint.
Every distinct nonadjacent pair with at least one selected endpoint
requires $k+1$ internally disjoint shortest paths in the original
graph whose internal vertices lie outside the selection.
[Definition 2.2(ii)](https://arxiv.org/html/2612.20000v1#S2)

## Motivation

This is a partial resolution of the outer branch of Problem 1.
The source's Theorem 6.8 applies for $n\ge2k+6$. Its highest-fault
mutual endpoint and finite small-order table have different scopes.
The exact subcubic interval and the adjacent-order results address
separate ranges. The post-subcubic degree-three interval is distinct
from the variable-degree intervals here.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8) · [Degree-three interval](https://github.com/the-omega-institute/trureturing/issues/45142)

## Gap

A ground triple is active if it contains at least one selected pair.
Every active triple must leave at least $k+1$ omitted pairs disjoint
from it. At $m$ omissions this caps the number of edges meeting the
triple at $m-k-1$. The touch count is the sum of the three degrees
minus the number of omitted edges internal to the triple.
[Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1)

## Route

For $i=0,1,2$, the maximum number of edges in a noncomplete
omission graph with active-triple touch cap $3d+i$ is $b_i$.
When the total degree is at least $dn$, pairs outside the closed
neighborhood of a maximum-degree vertex give a degree bound of
$d+i$. With total degree at least $dn$ and cap $3d+1$, the vertices of
degree $d+1$ form a clique. With total degree at least $dn$ and cap
$3d+2$, a degree-$d+2$ vertex neighbors every other vertex above degree
$d$. Under the same density and cap, if there is no degree-$d+2$ vertex,
at most two closed neighborhoods cover all degree-$d+1$ vertices.
These facts bound the total degree at each cap.

The lower endpoint makes $m_0>b_0$. Thin any putative larger selection
to $m_i$ omissions at the last failed capacity test. The resulting
touch cap is $3d+i$, which rules out that omission count.

For attainment at cap $3d+i$, take $i$ disjoint cliques of order
$d+2$ and a graph with maximum degree $d$ on the remaining $q$
vertices. Use cyclic shifts of lengths $1$ through $\lfloor d/2\rfloor$.
When $d$ is odd, add the matching from $j$ to $j+\lfloor q/2\rfloor$
for $0\le j<\lfloor q/2\rfloor$. This leaves one unmatched vertex
when $q$ is odd. The residual graph has exactly $\lfloor dq/2\rfloor$
edges. Edges within any repeated clique offset the additional
degrees in the triple. For the third branch use the same cyclic
construction at degree $d+1$ on all $n$ vertices. The strict upper
endpoint ensures $m_3\le\lfloor(d+1)n/2\rfloor$. Trim the chosen graph
to the specified omission count.

## Falsifier

A feasible omission graph with $b_i+1$ edges at cap $3d+i$ contradicts
the corresponding capacity bound. An active triple meeting more than
$m_i-k-1$ edges in an attaining omission graph would defeat that branch.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityVariableDegree.outerShortest_variableDegree_exact`
states `IsGreatest` on attainable cardinalities under the original
`OuterShortest` predicate. At $(n,d,k)=(49,4,86)$, the first branch
gives $100$ omissions and maximum $1076$.

The odd-degree construction uses `FaultVisibility.offsetMatching q (q / 2)`
from `FaultVisibilityInterval`. Its edge count specializes
`offsetMatching_card` using $2\lfloor q/2\rfloor\le q$. The bound
`offsetMatching_degree_le` and the existence of the paired index give degree
one throughout the first $2\lfloor q/2\rfloor$ vertices. The other vertices
have degree zero. The construction uses `degree_sup_le` to bound the degree
after adding the matching and `omittedGraph_mono` to trim the omission graph.

## Triage

Tier 1 for this explicit uniform outer interval. Bounded arXiv,
OpenAlex, and repository searches found adjacent results and no covering
exact result. Classical cyclic nearest-neighbor and antipodal graph
constructions appear in Harary's maximal-connectivity work. Here the
matching supplies the required degree and edge count.
[Issue #45150](https://github.com/the-omega-institute/trureturing/issues/45150) · [Harary](https://doi.org/10.1073/pnas.48.7.1142)

## ASSUMED-UNVERIFIED

Literature priority beyond the checked sources remains unverified.
The linear order bound is sufficient and its optimal value is undetermined.
[Issue #45150](https://github.com/the-omega-institute/trureturing/issues/45150)
