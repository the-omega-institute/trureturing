---
slug: ha-2026-adjacent-degree-spanning-tree
bibkey: ha2026adjacentdegree
doi: 10.48550/arXiv.2611.01020
url: https://arxiv.org/html/2611.01020v1#S4.Thmtheorem1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41.ha_problem_4_1
---

# An independent degree-sum condition for a spanning tree

## Problem

For an integer $k\ge 2$, does every connected graph $G$ of order $n$ satisfy
$\Delta_2(G)\le k+2$ if $\sigma_{k+1}(G)\ge \frac{k+1}{k}(n-2)+1$?
[Ha, arXiv:2611.01020v1, Problem 4.1](https://arxiv.org/html/2611.01020v1#S4.Thmtheorem1)

## Motivation

The condition measures degrees in the ambient graph on independent vertex
sets. Its conclusion bounds the sum of degrees in the spanning tree along
each tree edge.

## Gap

The printed Theorem 1.5 uses the different assumption $\sigma_k(G)\ge n-1$.
Problem 4.1 requires control of an independent set of $k+1$ vertices.
[Theorem 1.5](https://arxiv.org/html/2611.01020v1#S1.Thmtheorem5)

## Route

Maximize the order of a partial tree that satisfies the edge bound, then
minimize its leaf count. A saturated star yields an independent set of
$k+1$ leaves directly. Otherwise a Hall matching bounds the number of
neighbors of an outside vertex in the partial tree. Branch exchanges and an
incidence count give $k$ independent leaves with total ambient degree at
most the order of the partial tree minus one. Adding an outside vertex
gives the contrapositive.

## Falsifier

A connected simple graph meeting the displayed degree-sum hypothesis in
which every spanning tree has a tree edge with degree sum above $k+2$.

## Evidence

The proof covers arbitrary finite vertex types and all natural $k\ge 2$.
It expresses $T$ as a tree on the entire vertex type with edges in $G$.
The exact hypothesis clears the positive denominator in the integers.
[Lean proof](../D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41.lean)

## Triage

The implication holds. In the absence of a bounded spanning tree the
independent degree sum is at most $n-2+\lfloor(n-2)/k\rfloor$. The complete
bipartite graph $K_{m,(k-1)m+2}$ with $m\ge k+1$ has order $km+2$ and
minimum independent $(k+1)$-set degree sum $(k+1)m$. All tree edges meet the
$m$-side. A vertex of degree $k+1$ in a bounded tree would force every neighbor
to be a leaf, so the tree would have order $k+2$. Here the order is larger,
and the $m$-side can support at most $km$ of the required $km+1$ tree edges.

## ASSUMED-UNVERIFIED

Priority beyond the sources checked in the literature search is unverified.
[Literature search](https://github.com/the-omega-institute/trureturing/issues/41369)
