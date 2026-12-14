---
slug: karpenkov-schulze-2026-ceva-cross-ratios
bibkey: karpenkovschulze2026phantoms
doi: null
url: https://arxiv.org/abs/2612.13977v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Projective/CentralProjectionWords.finite_projectionWordGroup_isCyclic
---

# Karpenkov–Schulze Problem 2.11

## Problem

> Can the Ceva coefficient be written as a product of cross-ratios in a natural way?

For every $N\ge 3$ and $n\ge 2$, take a real affine framed cycle with
$n-1$ frame points at each vertex. Require both brackets in the ratio
$[p_i\,p_{i+1}\,q_{i+1}]/[p_i\,p_{i+1}\,q_i]$ to be nonzero for each
cyclic index. The target is a product of ordinary projective line
cross-ratios equal to the product of these bracket ratios.
[Definition 2.4](https://arxiv.org/pdf/2612.13977v1#page=6) · [Problem 2.11](https://arxiv.org/pdf/2612.13977v1#page=8)

## Motivation

The coefficient is the cycle monodromy in the paper's stress equations.
The frozen central projection result gives a related projective
motivation by studying the group of maps along closed words on skew
complex planes. Here the object is the scalar coefficient of a real
framed cycle. [Primary text, §2](https://arxiv.org/pdf/2612.13977v1#page=6)

## Gap

The issue's literature screen identified the planar quadrilateral
formula of Karpenkov–Müller, the monodromy framework of Karpenkov et al.,
and the formula in Remark 6.4, which displays $M_6/M_5$ as a cross-ratio
and gives $M_5/M_6$ as the reduced-cycle coefficient for the stated
orientation. The passages
examined leave the arbitrary-dimension and arbitrary-length product
uncovered. [Issue #44352](https://github.com/the-omega-institute/trureturing/issues/44352) · [Literature note](../Library/LinearAlgebra/karpenkovschulze2026phantoms.md)

## Route

Take the homogeneous lifts $P_i,Q_i$ of Remark 2.2 and put
$F_i(x)=[x,P_i,Q_i]$. For a single common covector $h$ nonzero on every
$P_i$, use the projective line of the rank-two pencil $(h,F_i)$.
Use its two coordinate axes, the reflected projected predecessor and
the projected successor as the ordered cross-ratio arguments. The
reflection sends $[a:b]$ to $[a:-b]$. The local value is
$-F_i(P_{i-1})h(P_{i+1})/(F_i(P_{i+1})h(P_{i-1}))$.
The $h$-values cancel by cyclic reindexing, and bracket alternation
accounts for the sign. A collision of the reflected predecessor with
the successor contributes $1$ and is omitted.

## Falsifier

A cycle in the stated domain with a different filtered product would
invalidate the identity. An omitted factor different from $1$, a
retained quadruple with a repeated point, or a change in the factors
under transport of the points and the common covector would invalidate
the corresponding geometric claim.

## Evidence

The public Lean theorem states the identity with the last coordinate as
common covector. It also states equality of the filtered products for
any admissible common covector, surjectivity of each pencil, evaluation
on projective points, the exact criteria for a factor to equal $1$ and
for the four points to be distinct, and
preservation of values and retained indices under simultaneous
transport. The Lean theorem is frozen, and Reg value-dependence is
verified with source equivalence.
[Lean source](../D5/S3/Geometry/Projective/CevaCrossRatio.lean)
[Frozen record](../Golden/Frozen/state/D5/S3/Geometry/Projective/CevaCrossRatio.lean.json)
[Reg source](../Reg/D5/S3/Geometry/Projective/CevaCrossRatio.lean)

## Triage

Tier 1. The question is explicitly posed in the 2026 preprint.
The issue preregisters the common-covector construction with the full
bracket domain and a bounded prior-art screen. The factorization uses
one local pencil per vertex and works even when the affine intersection
in Remark 2.10 fails to exist. Individual factors can depend on the
auxiliary hyperplane. Its transport by a projectivity preserves the
individual factors, and its admissible replacement preserves the full
product. [Issue #44352](https://github.com/the-omega-institute/trureturing/issues/44352)

Exact calculation for the planar triangle with vertices
$(0,0),(2,0),(0,2)$ and respective frame points $(1,1),(1,2),(1,0)$
gives edge ratios $(2,-1,1)$. In homogeneous coordinates $(X,Y,Z)$,
the vertex factors are $(1,-2,1)$ for $h=Z$ and $(3,-2,1/3)$ for
$h=Z+X$. The second covector retains all three vertices. Both
filtered products are $-2$.

## ASSUMED-UNVERIFIED

Publication priority beyond the issue's literature screen remains
unverified.
[Issue #44352](https://github.com/the-omega-institute/trureturing/issues/44352)
