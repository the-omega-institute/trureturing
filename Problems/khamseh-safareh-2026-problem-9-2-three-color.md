---
slug: khamseh-safareh-2026-problem-9-2-three-color
bibkey: khamsehsafareh2026doublestars
doi: 10.48550/arXiv.2612.18292
url: https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.result
---

# Khamseh–Safareh Problem 9.2, the three-color formula

## Problem

Question 1.2 asks whether, for every $t\geq3$ and $1\leq a\leq b$,
```math
R^t_{t-1}(D(a,b))=\max\{R^t_{t-1}(K_{1,b+1}),a+b+2\}.
```
The final sentence of Problem 9.2 asks about failure in two regimes.
This entry treats $t=3$ with $R^3_2(K_{1,b+1})\geq a+b+2$.
The balanced limit and linear-excess questions earlier in Problem 9.2
have separate dossiers. [Question 1.2](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem2) · [Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2) · [Affine palettes for $t\geq4$](khamseh-safareh-2026-problem-9-2-affine-palette.md) · [Balanced limit](khamseh-safareh-2026-problem-9-2-limit-existence.md) · [Balanced linear excess](khamseh-safareh-2026-problem-9-2-linear-excess.md)

## Motivation

The forcing order is the least complete host order at which every
edge coloring in the given palette contains an ordinary copy omitting
a single common color. A copy is a vertex injection preserving all
tree edges in the complement of the omitted color graph. Extra host
edges are allowed. The two centers of $D(a,b)$ are adjacent and have
$a$ and $b$ pendant leaves. The larger center has degree $b+1$.
[Definition 1.1](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem1) · [Library note](../Library/EdgeLabeling/khamsehsafareh2026doublestars.md)

## Gap

When the comparison host has one spare vertex, a single common
neighbor in the omitted color can be left unused. This family
requires two such neighbors for every eligible pair of centers and
an exact star threshold at the same host order. [Issue #44384](https://github.com/the-omega-institute/trureturing/issues/44384)

## Route

Fix $a\geq4$, set $b=2a+2$, and let $N=3a+5$. In $K_{N-1}$ use
three parts of size $a+1$ and one extra vertex. Edges inside a part
and from that part to the extra vertex have the part's color.
Edges between parts have the third color. Every vertex has degree
$a+1$ in every color and degree $b$ after omitting any color.

At any order $n\geq N$, if some vertex had at most $b$ neighbors
after each color omission, each color degree there would be at
least $n-1-b$. The three color degrees sum to $n-1$, but
$3(n-1-b)>n-1$ because $n-1\geq3a+4$. Thus a color-omitting star
with $b+1$ leaves is forced at $N$. Restricting the three-part
coloring gives avoidance at all smaller orders. [Lemma 2.1](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem1) · [Uniform construction](https://github.com/the-omega-institute/trureturing/issues/44384#issuecomment-7716018707)

For the double star, color $K_N$ by the Greenwood–Gleason
coloring on the 16 residue classes modulo 16. Between distinct
classes use the base color and within each class use color zero.
The base groups nonzero XOR differences into the three
multiplicative cosets of the order-five subgroup of
$\mathbb F_{16}^{\times}$. For each color and each pair nonadjacent
in that color, including equal base vertices, the finite
certificate gives at least two distinct common neighbors in
that color. Reduction modulo 16 is surjective since $N\geq17$.
For any eligible center pair, the two neighbors lift to distinct
host vertices unavailable as either center or any leaf. An
embedding would use $a+b+2=N-1$ vertices and leave only one
unused. This is the obstruction in condition (C4) at slack one.
[Lemma 2.2(C4)](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem2)

## Falsifier

An eligible base pair with fewer than two common neighbors in
the omitted color would invalidate the finite certificate. A
color-omitting star with $b+1$ leaves in the three-part coloring,
or an avoiding coloring for that star at $N$, would invalidate
the threshold calculation.

## Evidence

The staged module uses the ordinary-copy and forcing definitions
from `AffinePalette`. The private theorem `family_counterexamples`
states the least star forcing order and proves that every
double-star forcing order strictly exceeds the formula's
right-hand side. The public `result` consumes both parts at
$(a,b)=(4,10)$ to prove the literal negation of the universal
`claim`. The bounded-enumeration refutation designates `result`
as the sole public theorem and exempts it from the §3.9 Reg mirror.

## Triage

For every $a\geq4$ and $b=2a+2$, the staged result gives
```math
R^3_2(D(a,b))\geq3a+6>3a+5
=\max\{R^3_2(K_{1,b+1}),a+b+2\}.
```
The first inequality is expressed by excluding every forcing
order through $3a+5$. The result addresses failure of the
universal formula in the specified three-color regime. It
gives a lower bound for the double star in this family.
[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)
