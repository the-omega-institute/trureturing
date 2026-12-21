---
slug: khan-hayat-haidar-2026-eight-adjacency-leading-constant
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/abs/2612.29991v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.Generator
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim
---

# The eight-adjacency join excess coefficient

## Problem

Khan, Hayat and Haidar ask for the leading constant of $E_k(s)$. At multiplicity eight, $E_8(s)$ is the supremum of the difference between the eight-adjacency dimensions of the one-vertex join and the base graph. The class contains every finite positive-order simple graph with base dimension at most $s$ and a feasible eight-adjacency generator in the join, including disconnected graphs. Determine the limit of $E_8(s)/s^3$ through the natural budgets. [Published question](https://arxiv.org/html/2612.29991v1#S9.SSx1) · [Definition and cubic order bounds](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem3) · [Literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md)

## Resolution

The limiting coefficient is $1/120$. An upper bound charges each outside vertex with six basis nonneighbors to the twenty triples of those nonneighbors. For the lower bound, the sublines over the field of order five partition triples on the projective line of each finite extension. Quadratic interpolation lifts the sublines to transversal blocks, and copies on the residues modulo 67 give feasible graphs whose joins require all vertices. The budget gap is bounded at each fixed extension degree. [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.md) · [Issue](https://github.com/the-omega-institute/trureturing/issues/46316)
