---
slug: khan-hayat-haidar-2026-seven-adjacency-leading-constant
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/html/2612.29991v1#S9.SSx1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.tendsto_source_excess_ratio
---

# Leading constant of the seven-adjacency join excess

## Problem

Khan, Hayat and Haidar ask for the leading constant of $E_k(s)$ in Section 9 of *The k-metric dimension of joins and lexicographic products of graphs*. The case $k=7$ asks for the limit of $E_7(s)/s^2$ as the natural budget $s$ tends to infinity. For each $s$, $E_7(s)$ is the real supremum of $\operatorname{adim}_7(K_1+H)-\operatorname{adim}_7(H)$ over finite simple graphs $H$ of positive order with $\operatorname{adim}_7(H)\le s$ and a feasible 7-adjacency generator of $K_1+H$. Disconnected graphs are included. The adjacency distance is 0 at equality, 1 on edges and 2 otherwise. [Section 9](https://arxiv.org/html/2612.29991v1#S9.SSx1) · [Theorem 7.3 and the definition of excess](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem3) · [Bibliography](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md)

## Motivation

The paper proves quadratic growth at $k=7$. The coefficient quantifies the largest fraction of pairs in a minimum base generator that can support distinct forced vertices of the join. [Theorem 7.3](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem3)

## Gap

A sharp upper bound must count the deficient vertices at quadratic scale. A matching lower bound requires nearly pair-saturating five-point blocks that can coexist as the prescribed nonneighbor sets of actual vertices.

## Route

For a base generator of size $t$, assign each deficient off-basis vertex with five nonneighbors the ten pairs in its nonneighbor set. Two such sets share at most one point, so there are at most $\lfloor\binom{t}{2}/10\rfloor$ of these vertices. At most $12t+7$ additional vertices suffice for the other repairs and the apex.

For the lower estimate, split into five residue groups and place transversals with coordinates $(a,b,a+b,a+2b,a+3b)$. Every two coordinate positions determine the transversal because their determinant is a unit modulo the common group size, which is coprime to six. Repeat within each group. Map the packing into $m=\lfloor s/42\rfloor$ copies of the paper's 42-vertex graph. Discard at most $861m$ blocks by charging distinct within-gadget pairs. Each retained block contributes one forced vertex. The finite bounds allow the budget to tend to infinity at fixed packing depth and then the depth to increase. [Graph construction](../Blueprint/D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.md)

## Falsifier

A pair shared by two counted five-point nonneighbor sets would defeat the upper charge. A repeated pair in the recursive packing or a block vertex with a different number of apex distinguishers would defeat the corresponding lower argument.

## Evidence

For all $s,d\in\mathbb N$, the real supremum satisfies
\[
s^2\le20E_7(s)+(512+38d)s+\frac{s^2}{5^d},\qquad
20E_7(s)\le s^2+240s+140.
\]
The real supremum is bounded through an equivalent finite extended-natural calculation. The empty budget class takes the value 0, and budgets of at least 42 contain the paper's 42-vertex graph. [Bounds and limit](../Blueprint/D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.md)

## Triage

### What the settlement shows

- **Proved.** The finite bounds above hold at every natural budget, by `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.source_excess_bounds`. For positive budgets `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.source_excess_ratio_bounds` gives their normalized form.
- **Proved.** The coefficient is $1/20$ by `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.tendsto_source_excess_ratio`. The pair count and realizable packings supply matching limiting coefficients and sharpen the source's quadratic-order result at $k=7$.
- **Open.** The exact finite-budget function is beyond these bounds. The dossier settles the source's coefficient question at $k=7$.

## ASSUMED-UNVERIFIED

Publication priority outside the title, citation and repository searches remains unverified. [Bounded search and preregistration](https://github.com/the-omega-institute/trureturing/issues/46300)
