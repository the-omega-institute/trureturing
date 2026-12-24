---
slug: lau-2026-conjecture-three-one
bibkey: lau2026cutmergependant
doi: 10.48550/arXiv.2612.16288
url: https://arxiv.org/abs/2612.16288v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.result
---

# A counterexample to Lau’s Conjecture 3.1 on local antimagic total labelings

## Problem

Conjecture 3.1 on page 13 reads

> Every connected unicyclic tripartite graph G satisfies χlat(G) = 3. More
> generally, if G is a disjoint union of finitely many connected unicyclic
> tripartite graphs, then χlat(G) = 3.

The paper works with finite, simple, loopless graphs. Conjecture 3.1
imposes no additional restriction on graph order or number of components.
The order bound \(p\ge 2\) in Theorem 1.1 and the component count
\(c\ge 2\) in the preceding construction apply to those respective
statements. The finite-union sentence includes a one-component family.

An admissible labeling is a bijection from the disjoint sum of vertices
and edges to the integers from 1 through their combined count. A vertex
weight is its own label plus all incident edge labels. The weights at
adjacent vertices must differ. The minimum counts the distinct weights
achieved by one such labeling of the whole graph.
[Section 1, p. 1](https://arxiv.org/pdf/2612.16288v1#page=1) ·
[Conjecture 3.1, p. 13](https://arxiv.org/pdf/2612.16288v1#page=13)

## Motivation

Lau constructs connected and disconnected examples attaining three
weights by identifying vertices of paths and odd cycles. Conjecture 3.1
extends the observed minimum to every connected unicyclic tripartite
graph and every finite disjoint union of them.
[Theorem 2.2, pp. 3–4](https://arxiv.org/pdf/2612.16288v1#page=3) ·
[Section 3, pp. 12–13](https://arxiv.org/pdf/2612.16288v1#page=12)

## Gap

A triangle with three leaves attached at each hub has exactly four as
its local antimagic total chromatic number. Its ordinary chromatic
number is three. The second sentence has its own instance of the same
obstruction because the one-member disjoint union is isomorphic to the
connected example.
[Issue #43368](https://github.com/the-omega-institute/trureturing/issues/43368)

## Route

Give the hubs \(A,B,C\) labels \(1,2,3\) and the triangle edges
\(AB,BC,CA\) labels \(4,5,6\). Give the pendant edges consecutive triples
\(7,8,9\), \(10,11,12\), \(13,14,15\) at the three hubs respectively.
Label each leaf by 31 minus its incident edge label. The leaf labels
are exactly 16 through 24, all leaf weights are 31, and the hub weights
are 35, 44 and 56. All adjacent weights differ.

For the lower bound, assume an admissible labeling has at most three
weights. The triangle forces three distinct hub weights, so every
vertex weight is one of them. Write \(a<b\) for the two smallest.
Their sum is at least \(1+\cdots+11+1=67\), since eleven distinct
labels occur and the common edge contributes twice. The nine leaves
use eighteen distinct labels and their weights sum to at most
\(7+\cdots+24=279\). The three leaves at the lightest hub each weigh
at least \(b\) and the remaining six each weigh at least \(a\).
It follows that \(2a+b\le93\), hence \(a\le26\) and \(b\ge41\).
The three leaves at the lightest hub have total weight at most
\(a+22+23+24\le95\). Their edge labels are part of the hub weight,
and their three vertex labels have sum at most \(22+23+24\).
Their lower bound \(3b\ge123\) is incompatible with that upper bound.

## Falsifier

A bijective total labeling with unequal adjacent weights and at most
three distinct vertex weights would contradict the lower bound. A
repeated label, missing interval element or equal adjacent weights
in the displayed assignment would invalidate attainment.

## Evidence

The Lean model uses Mathlib's finite simple graphs, their unordered
edge sets and their incidence sets. The bijection ends in the literal
inclusive natural interval, and the minimum predicate includes both
the universal lower bound and attainment. The connected class uses
the repository's finite unicyclic predicate and ordinary chromatic
number exactly three, matching the odd-cycle context and the paper's
distinction from bipartite graphs. The finite family may have different
vertex types in different components. Its disjoint union is the
supremum of the copies carried by their distinct inclusions. The formal
index type may be empty. The refutation uses a one-element index type.

The two exact minima specialize to the same graph before and after
transport along the singleton union isomorphism. The public theorem
`result` has type `¬ claim`, where `claim` is the conjunction of the
two universal sentences.
[Lean source](../D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.lean) ·
[Literature note](../Library/EdgeLabeling/lau2026cutmergependant.md)

## Triage

Tier 1 named conjecture in the 2026 versioned preprint. The preregistered
screen found arXiv v1 only, no matching GitHub issue or pull request in
the exact-ID and antimagic searches, and no indexed citations in DataCite
or OpenCitations. The closest results identified in that screen concern
even leaf multiplicities or an additional labeling restriction.
[Preregistration #43368](https://github.com/the-omega-institute/trureturing/issues/43368)

### What the settlement shows

Three-colorability and a single odd cycle do not constrain the incidence
sums enough to force three total weights. The pendant labels at the
lightest hub yield incompatible bounds under that restriction. The
explicit construction attains four for this graph. Lau's Theorem 2.2
still supplies families with minimum three among its nonbipartite
members. The counterexample leaves the general pendant-path problem in
Problem 3.3 open. [Theorem 2.2](https://arxiv.org/pdf/2612.16288v1#page=3) ·
[Problem 3.3](https://arxiv.org/pdf/2612.16288v1#page=12)
[Issue #43368](https://github.com/the-omega-institute/trureturing/issues/43368)

## ASSUMED-UNVERIFIED

Literature priority beyond the preregistered search remains unverified.
