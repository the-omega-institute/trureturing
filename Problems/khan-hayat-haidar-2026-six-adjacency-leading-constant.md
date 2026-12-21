---
slug: khan-hayat-haidar-2026-six-adjacency-leading-constant
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/html/2612.29991v1#S9.SSx1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.Generator
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim
---

# The six-adjacency join excess coefficient

## Problem

Khan, Hayat and Haidar state that “the leading constant of $E_k(s)$ is unknown” in §9.1. The case $k=6$ asks for the limit of $E_6(s)/s^2$. For a natural budget $s$, $E_6(s)$ is the real supremum of $\operatorname{adim}_6(K_1+H)-\operatorname{adim}_6(H)$ over finite simple graphs $H$ of positive order with $\operatorname{adim}_6(H)\le s$ and a feasible six-adjacency generator of the join. Disconnected graphs are allowed. Adjacency distance is zero at equality, one on edges and two otherwise. [Author question](https://arxiv.org/html/2612.29991v1#S9.SSx1) · [Definition and bounds](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem3) · [Shared literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md)

## Motivation

Theorem 7.3 proves quadratic growth at multiplicity six, including a family with at least $p^2$ excess at budget $4p$. A sharp coefficient needs a uniform upper bound on the same feasible class and graphs approaching that bound along all sufficiently large natural budgets. [Theorem 7.3](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem3)

## Gap

The quadratic order estimate leaves a gap between its lower and upper constants. The upper bound needs a sharper count of the deficient vertices. The lower bound needs packings that realize the same leading constant in feasible graphs.

## Route

For a base generator $S$, put $A_x=S\setminus N_H(x)$. Outside vertices with four basis nonneighbors have outside sets intersecting in at most one point, because the symmetric difference of two such sets has size at least six. Charge each of these vertices to the six unordered pairs in its set. Adding the outside vertex itself supplies the missing distinguisher for its pair with the apex. The smaller deficiencies and those inside $S$ need only linearly many additional vertices.

For the lower bound use $n=9\lfloor s/9\rfloor$ old points in completely joined copies of the nine-point graph on pairs of residues modulo three, adjacent within each copy when both coordinates differ. At each nontrivial packing step, split the available points into four groups of equal size, taking the largest odd size that fits. Over $\mathbb Z/m\mathbb Z$, the coordinates $(a,b,a+b,a+2b)$ cover every pair in distinct groups exactly once. Recursion within groups to depth $d$ leaves at most $7dn+n^2/(2\cdot4^d)$ pairs uncovered. Discard each block that repeats a copy, charging it to a distinct within-copy pair. Join a clique of block vertices to the old points, using each block as the old nonneighbors of its vertex. The old points generate the base. In the join, the tight apex pairs with block vertices and uncovered points force every vertex, and the full join is itself a generator.

## Falsifier

A feasible graph exceeding the finite upper bound at its budget, or a budget and depth for which the supremum falls below the finite lower bound, would falsify the corresponding estimate.

## Evidence

The finite bounds hold for every natural budget $s\ge9$, and the lower bound holds at every natural depth $d$.

| Lean theorem | Bound |
| --- | --- |
| E6_upper | $E_6(s)\le s^2/12+10s+6$ |
| E6_lower | $E_6(s)\ge (1/12-1/(12\cdot4^d))s^2-(6+2d)s$ |
| tendsto_E6_div_sq | $\lim_{s\to\infty}E_6(s)/s^2=1/12$ |

The lower bound first fixes depth for the desired accuracy and then sends the budget to infinity. Join feasibility makes both dimensions finite, and restriction of a join generator to the old vertices gives a base generator, so natural subtraction agrees with the published difference. The nine-point construction gives an eligible graph at every budget $s\ge9$. [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.md)

## Triage

The leading constant at $k=6$ is $1/12$. [Problem and literature screen](https://github.com/the-omega-institute/trureturing/issues/46285)

## ASSUMED-UNVERIFIED

Publication priority outside the bounded search remains unverified. [Search scope](https://github.com/the-omega-institute/trureturing/issues/46285)
