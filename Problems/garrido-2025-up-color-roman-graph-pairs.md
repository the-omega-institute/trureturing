---
slug: garrido-2025-up-color-roman-graph-pairs
bibkey: garrido2025upcolordomination
doi: 10.48550/arXiv.2502.07248
url: https://arxiv.org/abs/2502.07248v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.problem_5_4_false
---

# Realizable up-color and Roman domination pairs for a, b ≥ 2

## Problem

Garrido-Vizuete, Guevara, Márquez and Robles ask in the paragraph immediately following Problem 5.6:

> Additionally, identify pairs of integers a, b ≥ 2 such that there exists a graph G with Ωuc(G) = a y γr(G) = b.

The same finite simple undirected graph must realize both minima. The graph convention allows disconnected graphs. [Paragraph on p. 22](https://arxiv.org/pdf/2502.07248v1#page=22) · [Adjacent pairs paragraph](https://arxiv.org/html/2502.07248v1#S5.p7.1)

## Motivation

The tree question compares two minima on a fixed graph. The adjacent question asks for a joint range as the graph varies. Disjoint union lets component witnesses contribute additively to both coordinates. [Numbered tree question](https://arxiv.org/html/2502.07248v1#S5.Thmtheorem6) · [Adjacent pairs paragraph](https://arxiv.org/html/2502.07248v1#S5.p7.1)

## Gap

Garrido and coauthors give the minima (q, 2) for a clique of order q + 1 with q ≥ 1. The necessary inequality follows from the standard Roman construction and the comparison with ordinary domination. The remaining step is simultaneous attainment for every admissible pair. The bounded search for #45352 found no earlier characterization with that scope. [Clique values, p. 11](https://arxiv.org/pdf/2502.07248v1#page=11) · [Cockayne et al., Roman domination in graphs](https://doi.org/10.1016/j.disc.2003.06.004) · [Issue #45352](https://github.com/the-omega-institute/trureturing/issues/45352)

## Route

Label a minimum ordinary dominating set by twos and its complement by zeros to obtain γr ≤ 2γ. Every up-color dominating set is an ordinary dominating set and contributes at least one per selected vertex, giving γ ≤ Ωuc. Together these imply b ≤ 2a for every realizing graph.

The Lean proof uses componentwise additivity to obtain simultaneous attainment. Restriction and recombination of feasible witnesses give additivity for both minima. It uses the published clique values and the singleton minima (1,1). If b = 2t, combine a clique of order a − t + 2 with t − 1 disjoint edges. If b = 2t + 1, realize (a − 1,2t) and add a singleton. In the odd case b ≤ 2a implies t ≤ a − 1, which makes the even construction feasible. [Proof](../Blueprint/D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.md)

## Falsifier

A graph realizing a pair with b > 2a would refute necessity. An admissible pair with b ≤ 2a that no finite simple graph realizes would refute sufficiency.

## Evidence

The Lean theorem `graph_pairs_iff` quantifies over natural numbers a and b with 2 ≤ a and 2 ≤ b. It gives both directions. Its existential binds the vertex type, a finite enumeration of that type and one simple graph on it. The natural-number range represents exactly the integer inputs in the question.

## Triage

The realizable pairs with a,b ≥ 2 are exactly those satisfying b ≤ 2a. [Numbered tree question](garrido-2025-up-color-domination-problem-5-6.md)

## ASSUMED-UNVERIFIED

The issue records the scope of the prior literature search. Publication priority and complete literature coverage remain unverified. [Issue #45352](https://github.com/the-omega-institute/trureturing/issues/45352)
