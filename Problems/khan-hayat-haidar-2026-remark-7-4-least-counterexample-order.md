---
slug: khan-hayat-haidar-2026-remark-7-4-least-counterexample-order
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/html/2612.29991v1#S7.Thmtheorem4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.least_counterexample_order_four
---

# Remark 7.4 on the least order of an additive four counterexample

## Problem

Can an eleven-vertex finite simple graph $H$ with a feasible single-vertex join violate
\[
\operatorname{adim}_4(K_1+H)\le \operatorname{adim}_4(H)+4?
\]
A feasible counterexample requires a 4-adjacency generator of $K_1+H$. [Remark 7.4](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem4) · [Literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md)

## Motivation

The paper reports the stronger bound with additive three through order ten and exhibits a counterexample of order twelve. [Remark 7.4](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem4) · [Theorem 7.2](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem2)

## Gap

Order eleven requires a universal argument without a degree hypothesis.

## Route

Write $s=\operatorname{adim}_4(H)$. If $s\le7$, the size bound from the finite-set repair gives an excess of at most four. If $s\ge8$ and the order is at most eleven, feasibility makes the entire join a generator of size at most twelve. For the order-twelve graph $H_{4,4}$, the pair consisting of the new vertex and the column-zero vertex of each row forces that entire row into every join generator.

## Falsifier

A feasible counterexample at order at most eleven or failure of the dimension comparison for the graph of order twelve would defeat the corresponding part of the least-order certificate.

## Evidence

The verified source graph is on $\mathrm{Fin}(4)\times\mathrm{Fin}(3)$. Its eight vertices in the two nonzero columns form a 4-generator. Its join is feasible, and every 4-generator of the join consists of all thirteen vertices. The exact dimensions are eight and thirteen, respectively. [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.md)

## Triage

### What the settlement shows

- **Proved.** The additive four bound holds for every feasible graph through order eleven by `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_four_additive_of_card_le_eleven`.
- **Proved.** The least counterexample order is twelve by `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.least_counterexample_order_four`. The finite example is the paper's $H_{4,4}$.
- **Proved.** The exact excess $E_4(s)$ is determined on its entire feasible domain by the separate exact-excess theorem. [Exact four-adjacency excess](./khan-hayat-haidar-2026-remark-7-4-exact-four-excess.md)

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded search remains unverified. [Literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md)
