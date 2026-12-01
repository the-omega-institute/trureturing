---
slug: magyar-martin-consecutive-blow-up-triangle-factors
bibkey: magyarmartin2002tripartite
doi: 10.48550/arXiv.1605.06647
url: https://arxiv.org/abs/1605.06647v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.result
---

# Magyar–Martin Conjecture 5.1 on triangle factors in blow-ups

## Problem

In *Tripartite Version of the Corrádi–Hajnal Theorem*, arXiv:1605.06647v1,
Section 5, printed and PDF page 21, The authors state Conjecture 5.1 as follows.

> Let $G$ be a graph and $t$ be a positive integer so that both of the blow-up
> graphs $G(t)$ and $G(t+1)$ can be covered with triangles. Then $G$ itself
> can be covered with triangles.

| Source clause | Lean counterpart |
| --- | --- |
| A finite graph $G$ | `G : SimpleGraph (Fin n)` for arbitrary $n$. Relabelling by a bijection preserves adjacency and triangle partitions, including on every blow-up. |
| A positive integer $t$ | `t : ℕ` with `0 < t`. |
| Uniform blow-up $G(t)$ | `G.comap Prod.fst` on `Fin n × Fin t`. Edges are exactly the lifts of original edges. |
| Can be covered with triangles | `HasTriangleFactor` gives a finite family of three-vertex cliques with exactly one member through every vertex. |
| Both blow-ups can be covered, so $G$ can be covered | `claim : Prop` takes the conjunction of the blow-up factors as premise and asserts the base factor. `result : ¬ claim` refutes this implication at $n=33$ and $t=2$. |

[Conjecture 5.1](https://arxiv.org/pdf/1605.06647v1#page=21) · [Definitions](https://arxiv.org/pdf/1605.06647v1#page=2)

## Motivation

The authors propose consecutive blow-up descent as a way to remove the
large-part condition from Theorem 1.2. The printed descent implication
applies to arbitrary graphs and has no degree condition.
[Section 5](https://arxiv.org/pdf/1605.06647v1#page=21)

## Gap

The witness has 11 vertices in each part and partite minimum degree two.
Theorem 1.2 requires at least eight neighbors in each other part at this
size. Descent under the degree condition and removal of the large-part
hypothesis of that theorem remain outside the scope of this example.
[Theorem 1.2](https://arxiv.org/pdf/1605.06647v1#page=2)

## Route

Use hubs $h_k$ for $k=0,1,2$. In each of two blocks of size $m=2,3$,
use left and right rows $L_{m,i,k}$ and $R_{m,i,k}$ with
$i\in\mathbb Z/m\mathbb Z$ and $k=0,1,2$. Join pairs within row triples
and within the spoke triples $\{h_k,L_{m,i,k},R_{m,i+k,k}\}$. The colors
of the hub, left and right vertices at position $k$ are $k,k+1,k+2$
modulo 3.

In the $t$-clone blow-up for $t=2,3$, use the spokes of block $t$,
with hub clone $i$ and peripheral clone zero. The cyclic shifts on the
right rows are permutations. Use row triangles at each remaining clone
index. These partitions have 22 and 33 triangles, respectively.

In the base graph, a factor would cover $h_0$ with a spoke in left row
$i$, which excludes that row triangle. Position 1 in that row forces its
spoke. This excludes right row $i+1$ and forces the spoke through position
0 of that right row. Both distinct spokes would then cover $h_0$.
The proof checks the local triangle incidences used in this argument.

## Falsifier

An extra clique at a vertex used in the forcing argument, or an uncovered
or multiply covered vertex in either proposed clone partition, would
invalidate the corresponding certificate.

## Evidence

The Lean witness `balancedCounterexample` verifies proper coloring,
three color fibers of size 11, the partite minimum degree, both
blow-up partitions, and base exclusion for one graph. The designated
result applies the closed claim to this graph at $t=2$.
[Lean source](../D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.lean)

## Triage

Tier 1. The typed resolution is `Refuted`. The utility header selects
`result` for the designated-refutation registration exemption. It is the
sole public theorem. The coloring and degree checks are fields of the
witness graph's certificate, and the supporting lemmas are private.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/37345)

## ASSUMED-UNVERIFIED

Independent priority and the journal version's exact wording are unverified.
The bounded literature search checked the paper title, authors, conjecture
number and consecutive blow-up terminology. It identified adjacent work on
dense factor thresholds. The independent follow-up could access the primary
arXiv PDF, while DNS failure prevented new checks of the later papers.
[Preregistered search](https://github.com/the-omega-institute/trureturing/issues/37345)
