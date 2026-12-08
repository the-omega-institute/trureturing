---
slug: boyer-kuenzel-lyle-pellico-2025-problem-one
bibkey: boyerkuenzellylepellico2025wellhued
doi: 10.48550/arXiv.2506.04993
url: https://arxiv.org/html/2506.04993v1#Thmproblem1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.result
---

# Boyer, Kuenzel, Lyle and Pellico, Problem 1

## Problem

Section 3 of *Well-hued graphs with first difference two*, arXiv:2506.04993v1,
asks the following in Problem 1.

> Characterize all connected well-hued graphs with sequence
> $(2,4,\dots,2k,2k+1,\dots,n(G))$ where $2k+1<n(G)<3k$.

The quote is from the CC BY-NC-SA 4.0 version of the paper.
[Problem 1](https://arxiv.org/html/2506.04993v1#Thmproblem1)

## Motivation

The sequence records the common order of inclusion-maximal vertex sets that
induce a $j$-colorable graph, for $j$ from one to the chromatic number.
Colorings can be chosen separately on each set. Theorem 5 classifies the
connected case $n=2k+1$. Theorem 6 gives a characterization for connected
graphs with $k\geq2$ and $n\geq3k$ using a clique and a Hall condition on
the remaining vertices.
[Theorem 5](https://arxiv.org/html/2506.04993v1#Thmtheorem5) ·
[Theorem 6](https://arxiv.org/html/2506.04993v1#Thmtheorem6)

## Gap

Problem 1 asks for the strict intermediate band. The original paper's
endpoint theorems leave this band to be characterized.

## Route

For any finite simple graph $G$ of order $n\geq2k+2$, the specified
sequence ending at chromatic number $n-k$ holds exactly when its complement
$H$ is triangle-free and has a partition into sets $A$ and $B$ with
$|A|=k$, $B$ independent in $H$, and every $k$-element subset of $B$
matched to all of $A$ in $H$.

The proof uses the correspondence between colorings and matchings in the
triangle-free complement. The extension test at $n-k-2$ colors gives
triple exposure, which implies pair exposure in this order range. Tightness in the
Tutte odd-component bound gives a common deletion set whose complement
has only singleton components. The $k$-color extension property supplies
the required matchings. Conversely, within a perfectly matched set,
alternating-path augmentation extends a colorable set by one vertex
while preserving colorability at the same level. Together with the
extensions on the independent side at the larger color levels, this
gives the complete sequence.

## Falsifier

A graph in the theorem's order range with exactly one side of the
equivalence would falsify the characterization. The sequence compares
all inclusion-maximal induced colorable sets at each specified level.

## Evidence

The Lean declaration is
`D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.result`.
The proof uses Mathlib's `SimpleGraph.tutte` and follows the argument
developed in the repository issue. The problem and the earlier large-order
classification are due to Boyer, Kuenzel, Lyle and Pellico.
[Proof origin](https://github.com/the-omega-institute/trureturing/issues/41540#issuecomment-7502019904)

## Triage

### What the settlement shows

The strict lower bound in Problem 1 implies $n\geq2k+2$, so the same
equivalence classifies every connected graph in the requested band.
It also applies at and above $3k$, and to arbitrary finite graphs in the
full range $n\geq2k+2$. The statement allows every natural $k$. The boundary
$n=2k+1$ retains the separate classification in Theorem 5. For example,
the connected cycle $C_5$ has $k=2$ and sequence $(2,4,5)$. Its maximal
independent sets all have size two, since no singleton dominates the cycle
and any three vertices contain an edge. Every proper induced subgraph is
bipartite, since it lies in a path on four vertices. The whole odd cycle
requires three colors, so the maximal orders at two and three colors are
four and five. The complement is also a five-cycle and has independence
number two, so it cannot supply the independent side of size three in the
Hall partition.

## ASSUMED-UNVERIFIED

Priority for the intermediate-band characterization is unverified.
The literature search and its limits are recorded in the issue.
[Issue #41540](https://github.com/the-omega-institute/trureturing/issues/41540)
