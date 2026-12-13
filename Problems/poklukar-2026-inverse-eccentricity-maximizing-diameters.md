---
slug: poklukar-2026-inverse-eccentricity-maximizing-diameters
bibkey: poklukar2026extremaltrees
doi: 10.48550/arXiv.2612.16448
url: https://arxiv.org/abs/2612.16448v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.maximizing_diameter_iff
---

# Maximizing diameters for the inverse connective eccentricity index

## Problem

Darja Rupnik Poklukar, *Extremal Trees for Degree-Eccentricity Indices*,
arXiv:2612.16448v1, §7, writes:

> For $\Delta\geq 4$, an explicit classification of the maximizing diameters for
> $\xi_{ce}^{-1}$ would strengthen the finite characterization obtained here.

For each natural order $n$ and each exact maximum degree $4\leq\Delta\leq n-1$,
classify the diameters of every maximizing tree on $n$ vertices. The objective is
$\sum_v\operatorname{ecc}(v)/\deg(v)$, and every tie is part of the result.
[Source question](https://arxiv.org/html/2612.16448v1#S7)

## Motivation

Theorem 4.9 reduces the tree optimization to canonical caterpillars. Equation
(8) then gives the score at each feasible diameter. A candidate set whose size
is bounded solely in terms of $\Delta$ makes the final comparison explicit.
[Theorem 4.9](https://arxiv.org/html/2612.16448v1#S4.Thmtheorem9) · [Equation (8)](https://arxiv.org/html/2612.16448v1#S5.E8)

## Gap

A finite list indexed by every feasible diameter gives a maximization
procedure. The question asks which diameters can win. The additional step is to
solve the score comparison within each residue class, then compare its winners
across classes.

## Route

Put $c=\Delta-2$ and write $K=n-1-D$ for the number of extra leaves at diameter
$D$. Feasibility is $c\leq K\leq c(D-1)$. The lower bound forces a full spine
position and the upper bound is the total internal capacity.

A strict leaf transfer excludes any nonleaf off a diametral path in a maximizing
tree while preserving the vertex carrier and the exact maximum degree. On the
resulting spine, the marginal gain is strictly increasing in the attachment
count and in the eccentricity of a spine root. The optimal allocation fills
positions in decreasing eccentricity order. The only ambiguity is reflection of
the spine. Computing the rational inverse index of that allocation gives
Equation (8), including the zero-remainder case.

On a class $D=s+2ck$, the remainder of $K$ modulo $c$ and the parities of $D$
and $\lfloor K/c\rfloor$ are fixed. Substitution gives a strictly concave
quadratic. In a nonempty class, take the floor and ceiling of its rational
vertex in the $k$ coordinate and clamp both to the feasible integer interval.
There are $2c$ residue classes. Each nonempty class supplies at most two
diameters, and taking their union can only remove duplicates. Thus at most
$4c=4(\Delta-2)$ distinct candidate scores suffice. Retain every diameter whose
score equals the largest candidate score.

## Falsifier

An admissible integer diameter that wins on trees but fails the candidate
comparison would contradict the forward implication. An arithmetic winner
that is absent from the set of maximizing tree diameters would contradict the
reverse implication. An arithmetic tie counts on both sides.

## Evidence

`maximizing_diameter_iff` identifies the entire set of winning diameters.
Every arithmetic winner is realized by a canonical caterpillar transported to
`Fin n`. A finite carrier of order $n$ is equivalent to `Fin n`, and the
graph isomorphism preserves degree, distance and the index.
`maximizer_iff` gives the classification of all maximizing trees on an
arbitrary finite carrier of order $n$. `exists_maximizer_with_score` gives an
actual tree and identifies its index with the score at its diameter.

## Triage

Tier 1, theorem. The search retains at most $4(\Delta-2)$ diameters and includes
the extremal feasible diameters whenever they are nearest to their class
vertex. Global ties appear as concurrent winners of the final comparison. The
scope is the inverse connective eccentricity index for the exact-degree range
in the source question.

## ASSUMED-UNVERIFIED

The preregistered literature screen was limited to accessible records and did
not establish priority. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/43827)
