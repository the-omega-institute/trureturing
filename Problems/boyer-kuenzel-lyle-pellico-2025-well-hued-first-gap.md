---
slug: boyer-kuenzel-lyle-pellico-2025-well-hued-first-gap
bibkey: boyerkuenzellylepellico2025wellhued
doi: 10.48550/arXiv.2506.04993
url: https://arxiv.org/abs/2506.04993v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap.result
---

# Connected well-hued graphs with prescribed first gap

## Problem

Geoffrey Boyer, Kirsti Kuenzel, Jeremy Lyle and Ryan Pellico ask in
Section 5 of *Well-hued graphs with first difference two*, arXiv:2506.04993v1.

> Additionally, does there exist a connected well-hued graph with
> $a_2=a_1+j$ for any $4\leq j\leq a_1-2$?

The quoted question appears in the CC BY-NC-SA 4.0 version of the paper.

Here $a_k$ is the common order of inclusion-maximal vertex sets inducing
a $k$-colorable subgraph. The Lean theorem takes natural numbers $a,j$
with $4\leq j$ and $j+2\leq a$, exhibits a finite connected simple graph
on $2a$ vertices, and gives an order function with $a_1=a$ and
$a_2=a+j$. For every $k\geq1$ it gives existence of an inclusion-maximal
induced $k$-colorable vertex set and proves that every such set has order
$a_k$. Lean's `Maximal` uses inclusion on `Finset V`, and
`SimpleGraph.Colorable` is applied to the induced graph on the underlying
vertex set.

## Motivation

The question asks which first gaps can be realized by connected graphs,
given the first term of the well-hued sequence. Its quantifiers range over
every pair in the displayed interval. [Issue #41260](https://github.com/the-omega-institute/trureturing/issues/41260)

## Gap

Goddard, Kuenzel and Melville show in §3.2 of *Well-hued graphs* that a
corona is well-covered and that for $k\geq2$ its maximal induced
$k$-colorable vertex sets consist of a maximal induced $k$-colorable base
set together with every private leaf. The construction here applies this
published rule to a clique with pendant vertices and proves the resulting
orders for the whole prescribed range. [DOI 10.1016/j.dam.2022.06.010](https://doi.org/10.1016/j.dam.2022.06.010)

## Route

Take a clique on $m=a-j+2$ vertices, attach $r=j-2$ pendant vertices to a
distinguished clique vertex, then give each of the $m+r=a$ base vertices
its own private leaf. The graph is connected through the distinguished
vertex and has twice as many vertices as the base.

At $k=1$ each maximal independent set contains exactly one endpoint of
each private-leaf pair. Both endpoints are adjacent, and a pair missed by
the set would permit the insertion of its leaf.

For $k\geq2$, the selected clique vertices require distinct colors. If
at most $k$ clique vertices are selected, assign them distinct colors,
color the base pendants differently from the distinguished vertex, then
color the private leaves differently from their respective base vertices.
A fresh coloring of each candidate set permits insertion of every
nonclique vertex and insertion of clique vertices until their number
reaches $\min(k,m)$. Thus the common order is $a+r+\min(k,m)$ at
$k\geq2$, giving $a+j$ at $k=2$. For every positive $k$, the finite
family of induced $k$-colorable sets contains the empty set and has a
maximal member.

## Falsifier

For the existence statement, a falsifier would be an admissible pair for
which every candidate graph fails at least one clause. For this witness
family, an admissible pair with a maximal induced $k$-colorable set of a
different order would falsify the claimed profile.

## Evidence

The settling declaration is
`D5/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap.result`.
The source locator is the first paragraph of §5 in version 1.
[Boyer, Kuenzel, Lyle and Pellico, §5](https://arxiv.org/html/2506.04993v1#S5.p1.1)

## Triage

The theorem establishes the existence answer and gives the full
well-hued sequence of the specified family.

## ASSUMED-UNVERIFIED

The classification of connected well-hued graphs with first gap three is
an adjacent question. The theorem describes the sequence of the explicit
witness family for the existence question.
