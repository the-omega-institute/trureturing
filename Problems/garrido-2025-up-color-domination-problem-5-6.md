---
slug: garrido-2025-up-color-domination-problem-5-6
bibkey: garrido2025upcolordomination
doi: 10.48550/arXiv.2502.07248
url: https://arxiv.org/abs/2502.07248v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.problem_5_4_false
---

# Garrido and coauthors' Problem 5.6 on trees

## Problem

> Is it true for any tree T that Ωuc(T) ≤ γr(T)?

For every finite simple undirected tree, compare the minimum total color of an up-color dominating set, over all proper nonnegative-integer colorings, with the least sum of a Roman labeling. A selected vertex has positive color and an outside vertex sees a selected neighbor of strictly greater color. A Roman labeling takes values in {0,1,2}, with a two-neighbor for every zero. [Problem 5.6, p. 22](https://arxiv.org/html/2502.07248v1#S5.Thmtheorem6) · [Up-color definitions, pp. 1–3](https://arxiv.org/pdf/2502.07248v1#page=1) · [Roman definition, p. 11](https://arxiv.org/pdf/2502.07248v1#page=11)

## Motivation

Problem 5.4 concerns the number of colors at minimum up-color weight. Problem 5.6 compares the weight itself with a different minimum, where selected labels contribute at most two and the Roman labeling need not be proper. [Problem 5.4 and Problem 5.6](https://arxiv.org/pdf/2502.07248v1#page=22)

## Gap

Theorem 4.1 bounds up-color weight using ordinary domination, independent domination and chromatic number for connected graphs of order at least five. Its bipartite upper bound can exceed the Roman minimum. Theorem 4.5 minimizes weight for a fixed coloring. The tree question compares the global minima on every finite tree, including the singleton. The bounded search for #45352 found no earlier proof with that scope. [Theorem 4.1](https://arxiv.org/html/2502.07248v1#S4.Thmtheorem1) · [Theorem 4.5](https://arxiv.org/html/2502.07248v1#S4.Thmtheorem5) · [Issue #45352](https://github.com/the-omega-institute/trureturing/issues/45352)

## Route

In a connected graph with at least two vertices, a Roman optimum without a two is all ones. Replace the labels on one edge with two and zero to obtain an optimum with a two. GPT Pro supplied the bipartite construction. Orient the sides A and B so that A contains a Roman-two vertex. Color A with one, the Roman-twos in B with two, and the rest of B with zero. Select all Roman-twos, the Roman-ones in A, and a neighbor in A for each Roman-one in B. Roman witnesses dominate omitted zeros, and the chosen neighbors dominate omitted ones in B.

The selected vertices in A cost one each and the selected vertices in B cost two each. Overlaps among the selections on A only decrease the cost. This saves one unit for every Roman-two vertex in A, giving Ωuc(G) + 1 ≤ γr(G) on finite nontrivial connected bipartite graphs. Both minima are one on the singleton. A tree is connected and bipartite. [Proof](../Blueprint/D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.md)

## Falsifier

A finite tree with verified minima satisfying Ωuc(T) > γr(T) would refute the printed assertion.

## Evidence

The Lean theorem `problem_5_6` uses Mathlib's `SimpleGraph.IsTree` on an arbitrary finite vertex type. The definitions used in the statement minimize over feasible colorings and sets, and over feasible Roman labelings, respectively.

## Triage

The tree inequality holds. Nontrivial finite connected bipartite graphs satisfy the strict bound, and the singleton attains equality. The separately stated graph-pair question has its own resolution. [Adjacent graph-pair paragraph](garrido-2025-up-color-roman-graph-pairs.md)

## ASSUMED-UNVERIFIED

The issue records the scope of the prior literature search. Publication priority and complete literature coverage remain unverified. [Issue #45352](https://github.com/the-omega-institute/trureturing/issues/45352)
