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

Khan, Hayat and Haidar state that “the leading constant of $E_k(s)$ is unknown” in §9.1. At multiplicity eight, their question asks for the limit of $E_8(s)/s^3$ through the natural budgets. Here $E_8(s)$ is the real supremum of $\operatorname{adim}_8(K_1+H)-\operatorname{adim}_8(H)$ over finite simple graphs $H$ of positive order with $\operatorname{adim}_8(H)\le s$ and a feasible eight-adjacency generator of the join. Disconnected graphs are allowed. Adjacency distance is zero at equality, one on edges and two otherwise. [Author question](https://arxiv.org/html/2612.29991v1#S9.SSx1) · [Definition and bounds](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem3) · [Shared literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md)

## Motivation

Theorem 7.3 proves cubic growth at multiplicity eight, with $s^3/24^3\le E_8(s)\le22s^3$ for $s\ge96$ and a family with excess at least $1+p^3$ at budget $6p$ for every prime $p\ge8$. A sharp coefficient needs a uniform upper estimate and feasible graphs approaching the same coefficient through all sufficiently large natural budgets. [Theorem 7.3](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem3)

## Gap

The cubic-order estimate leaves a gap between its lower and upper constants. Closing it requires counting six-point deficiencies sharply, controlling the smaller deficiencies and realizing a packing of triples in feasible joins.

## Route

For a minimum base generator $S$ of size $t$, put $A_x=S\setminus N_H(x)$. Distinct outside vertices satisfy $|A_x\triangle A_y|\ge8$. Thus outside sets of size six intersect in at most two points, and their collections of twenty triples are disjoint. There are at most $\lfloor\binom{t}{3}/20\rfloor$ such vertices. Outside sets of size at most five intersect in at most one point, so at most $\binom{t}{2}+1$ vertices have such sets. Add the apex and each outside vertex with six basis nonneighbors, using the vertex itself as the missing old distinguisher. Join feasibility supplies seven old closed nonneighbors for each smaller deficiency and each deficient vertex inside $S$. The resulting excess bound is $1+\lfloor\binom{t}{3}/20\rfloor+7(t+\binom{t}{2}+1)$.

For the lower bound, fix a positive integer $d$ and put $r=5^d+1$. The projective images of the six-point subline over $\mathbb F_5$ in $\mathbb P^1(\mathbb F_{5^d})$ form a design in which every triple belongs to exactly one block. Projective transformations normalize ordered triples to $\infty,0,1$, giving existence and uniqueness of the subline through a triple. Replace each group index by $m=67(30q+1)$ points for a natural $q$. Quadratic polynomials over $\mathbb Z/m\mathbb Z$ evaluated at positions $0,\ldots,5$ lift each master block to $m^3$ transversal blocks. The Vandermonde determinant for any three distinct positions is a unit since $\gcd(30,m)=1$. Every old point is covered by a constant polynomial, and distinct lifted blocks intersect in at most two points.

Split the $m$ points in each group into complete copies of the graph on $\mathbb Z/67\mathbb Z$ whose closed nonneighbor sets are translates of $\{0,\pm1,\pm4,\pm16\}$. Join all distinct copies completely. Each block meets a group at most once, hence meets a copy at most once. Add a clique of block vertices, each having its six block points as its old nonneighbors. Distinct translates intersect in at most two points, so old-old pairs, old-block pairs and block-block pairs have at least ten, eleven and eight old distinguishers respectively. The old points generate the base. In the join, the apex and each block vertex have exactly eight distinguishers, namely the apex, that vertex and its six block points. These pairs force all vertices because the blocks cover the old points, and the full join is itself a generator.

## Falsifier

A feasible graph exceeding the finite upper bound at its budget, or a degree and budget for which the supremum falls below the finite lower bound, would falsify the corresponding estimate. An overlap violating the packing conditions or a pair with fewer than eight distinguishers in the proposed generator would defeat the lower-bound construction.

## Evidence

The finite upper bound holds at every natural budget $s\ge402$. For the lower bound let $r=5^d+1$ with $d\ge1$ an integer and $s\ge67r$ a natural budget.

| Lean theorem | Bound |
| --- | --- |
| E8_upper | $E_8(s)\le s^3/120+(7/2)s^2+7s+8$ |
| E8_lower | $E_8(s)\ge(1/120-1/(40r))s^3-(2010r/40)s^2$ |
| tendsto_E8_div_cube | $\lim_{s\to\infty}E_8(s)/s^3=1/120$ |

The construction has $n=rm$ old points and $\ell$ blocks with $20\ell=\binom{r}{3}m^3$. The base dimension is at most $n$ and the join dimension is exactly $n+\ell+1$. Choosing $q=\lfloor(s-67r)/(2010r)\rfloor$ gives $n\le s<n+2010r$. The lower bound first fixes $d$ for the desired coefficient accuracy and then sends $s$ to infinity, so the normalized quadratic error vanishes. Join feasibility makes both dimensions finite by restriction of a join generator to the old vertices. The construction with $d=1$, $q=0$ supplies an eligible graph for every $s\ge402$.

In the Lean module, `E8` is the real supremum of `excessValuesEight`. The upper bound uses `adim_join_eight_size`, and the lower bound uses `exists_projective_design`, `exists_quadratic_blocks` and `exists_block_graph`. The existing scoped Lean report records the three theorem declarations with axioms `Classical.choice`, `Quot.sound` and `propext`. The issue records the source-bound Reg evidence for their three registrations and tracks five unfinished supporting registrations. [Lean source](../D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.md) · [Proof and Lean evidence](https://github.com/the-omega-institute/trureturing/issues/46316)

## Triage

Tier 1, the eight-adjacency case of the leading-constant open question explicitly posed in §9.1 of the recent 2026 preprint. [Author question](https://arxiv.org/html/2612.29991v1#S9.SSx1)

The leading constant at $k=8$ is $1/120$, with the natural-budget limit proved by tendsto_E8_div_cube. [Problem and literature screen](https://github.com/the-omega-institute/trureturing/issues/46316)

## ASSUMED-UNVERIFIED

Publication priority outside the bounded search remains unverified. The issue records that an arXiv title and author search located v1, OpenAlex recorded zero citations and its broader text query returned HTTP 429, and searches of repository issues, pull requests, Lean sources and problem dossiers found no prior settlement of the eight-adjacency coefficient. [Search scope](https://github.com/the-omega-institute/trureturing/issues/46316)
