---
slug: mukherjee-ray-2026-unicyclic-connected-zero-forcing-polynomial
bibkey: mukherjeeray2026connected
doi: 10.48550/arXiv.2611.10985
url: https://arxiv.org/abs/2611.10985v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.result
---

# The connected zero forcing polynomial of a unicyclic graph

## Problem

Sanjay Mukherjee and Papi Ray ask in the first sentence of Problem 5.2 of
*On the connected zero forcing polynomial of finite trees*, arXiv:2611.10985v1
(2026), §5, printed p. 21. [Versioned problem](https://arxiv.org/html/2611.10985v1#S5.Thmtheorem2)

> Determine the connected zero forcing polynomial of a unicyclic graph.

For every finite connected simple graph with one undirected simple cycle,
the theorem gives the natural-coefficient polynomial whose coefficient at
each natural degree counts the vertex subsets of that size that induce a
connected subgraph and color the whole graph by ordinary zero forcing.
An already colored vertex can color its unique uncolored neighbor. The
supplied closed walk must be a simple cycle walk that traverses the unique
undirected cycle exactly once, with any starting vertex on the cycle and
either orientation. Uniqueness compares the undirected edge sets of simple
cycles. All natural degrees are included, from zero to degrees beyond the
number of vertices.

## Motivation

The polynomial records the complete size distribution of initially connected
forcing sets on an individual graph. The minimum connected forcing number
gives the least occupied degree. The higher coefficients distinguish how many
initial choices work at each size.

## Gap

Brimkov–Hicks obtain the minimum and analyze gaps on the cycle. Brimkov's
thesis gives the polynomial for a bare cycle, and Brimkov–Davila–Schuerger
enumerate connected forcing sets on trees. The bounded search recorded in
the preregistration identified no formula for all coefficients with arbitrary
trees attached to the unique cycle. [Library note](../Library/Certificates/mukherjeeray2026connected.md) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/33479)

## Route

Delete the cycle edges. Every resulting component is a tree rooted at its
sole cycle vertex. At a selected vertex $w$, let $F_w^0$ count rooted selections
that include every child of $w$, and let $F_w^1$ count those that omit one child
whose entire rooted subtree is a path. Each selected child contributes
its polynomial $F^0+F^1$. Thus $F_w^0$ multiplies the product over all
children by $X$, while $F_w^1$ adds, over eligible omitted children, $X$
times the product over the remaining children. The formal definition
computes the rooted sum at each vertex in one plus the difference between
the maximum depth in the forest and that vertex's depth, using natural
subtraction. The flag-specific states then use the computed child sums.

The full-cycle case multiplies $F_w^0+F_w^1$ over all cycle roots. The
other cases sum over distinct proper selected arcs of length at least two.
The omitted cycle vertices must have rooted path components. In the linear
order from one selected endpoint across the omitted arc to the other
endpoint, an interior position is blocked when its cycle vertex has a
child. An endpoint is blocked exactly when its actual rooted selection
omits a child. The sum includes a pair of endpoint flags only when no
two blocked positions are separated by at least two steps. Multiply the
rooted factors of the selected vertices, with the two endpoint states fixed
by those flags.

Two separated blocked positions give an initially uncolored fort, a set
that each outside vertex meets in either zero or at least two neighbors.
When there are no such positions, forcing from the two selected endpoints
covers the cycle and the remaining forces follow the rooted paths.
Restriction and disjoint union give size-preserving inverse maps for the
resulting cases.

## Falsifier

A finite connected simple graph with one undirected simple cycle, a simple
cycle walk around that cycle, and a degree where direct ordinary forcing
counts disagree with the formula would refute the result.
A particular failure would be a connected forcing set
with a proper arc and two separated blocked positions, or a selection that
passes the rooted and gap conditions but fails to force. The endpoint tests
use the status of the selected set itself.

## Evidence

The Lean result is
`D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.result`.
The native `coefficient G k` filters all finite vertex subsets by
cardinality, induced connectivity and ordinary zero forcing.
`UniqueCycle c` requires that `c` be a simple cycle and that the undirected
edge set of every simple cycle equal that of `c`.
`NativeForest` supplies the decomposition and `RootedEnumeration`
supplies the child recurrences. The proof partitions the vertex subsets
and identifies their size enumerator with the full-cycle product plus the
proper-arc sum. [Lean result](../D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.md)

## Triage

Tier 1 external problem, source year 2026. The result settles the
preregistered first sentence with a symbolic proof for every finite
unicyclic graph. [Issue #33479](https://github.com/the-omega-institute/trureturing/issues/33479)

### What the settlement shows

**Proved by `Polynomial.result`.** The distribution by size is determined by
the two rooted states and their compatibility across a cycle gap. Each
valid set occurs in exactly one case, which explains why the sum counts
labelled subsets once. All simple cycle walks around the unique cycle
produce the same polynomial, since their coefficients equal the same graph
counts.

**Scope.** The coefficientwise extrema asked for in the second sentence of
v1 Problem 5.2 and the log-concavity question in v2 Problem 6.2 are separate
questions. [Extrema registration](https://github.com/the-omega-institute/trureturing/issues/30379#issuecomment-6877492599) · [v2 question](https://arxiv.org/html/2611.10985v2#S6.Thmtheorem2)

## ASSUMED-UNVERIFIED

Worldwide literature coverage and priority are unverified.
