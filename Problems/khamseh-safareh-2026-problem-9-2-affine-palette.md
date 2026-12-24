---
slug: khamseh-safareh-2026-problem-9-2-affine-palette
bibkey: khamsehsafareh2026doublestars
doi: 10.48550/arXiv.2612.18292
url: https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.result
---

# Khamseh–Safareh Problem 9.2, palettes of at least four colors

## Problem

The final sentence of Problem 9.2 includes the question whether the
answer to Question 1.2 is negative for $t\geq4$. Question 1.2 asks whether
for every $t\geq3$ and $1\leq a\leq b$,
```math
R^{t}_{t-1}(D(a,b))=\max\{R^{t}_{t-1}(K_{1,b+1}),a+b+2\}.
```
The Ramsey number is the least order at which every edge coloring of the
complete graph into $t$ colors contains an ordinary copy omitting one
common color on all tree edges. An ordinary copy may have extra edges among
its image vertices. [Definition 1.1](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem1) · [Question 1.2](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem2) · [Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)

## Motivation

The proposed formula uses the order of the tree and the threshold of the
star at its higher-degree center. At the spanning order, a vertex blocked
from both centers can prevent a copy even when every coloring has the
required star. [Library note](../Library/EdgeLabeling/khamsehsafareh2026doublestars.md)

## Gap

The balanced three-color constructions address a different parameter range.
The affine construction supplies a bad coloring uniformly for every
$t\geq4$. The source and literature screen has Tier 1 coverage. [Issue #44357](https://github.com/the-omega-institute/trureturing/issues/44357)

## Route

Fix an odd prime $p\geq2t$. In $\mathbb F_p^2$, give slopes $2c$ and
$2c+1$ the color $c$ for $0\leq c<t$. Assign all other directions color
zero. If the center edge avoids color $c$, the distinct assigned slopes
through its two endpoints meet at a third point. That point is joined to
both centers in color $c$ and is unavailable as a leaf.

Set $a=(p^2-3)/2$ and $b=a+1$. At order $a+b+2=p^2$ every copy would
span, so it cannot leave out the common neighbor. This is condition (C4)
of the published embedding criterion at slack $e=p^2-a-b-2=0$, where
the two centers must have no common neighbor in the omitted color.
[Lemma 2.2(C4)](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem2)

In an arbitrary coloring,
fix a center and choose a color of minimum degree there. Some color has
degree at most $a$ since $p^2-1=2a+2\leq ta$. The other colors provide at
least $b+1$ neighbors. This is the degree-averaging argument behind the
star bound, specialized to the comparison order. [Lemma 2.1](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem1)

## Falsifier

For any allowed $t,p$, an eligible center edge without a common neighbor
in the omitted color would invalidate the affine argument. A coloring
of $K_{p^2}$ without an ordinary color-omitting $K_{1,b+1}$ would
invalidate the star comparison.

## Evidence

The GID `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.result`
proves both finite-host clauses for every permitted prime. It also proves
that the least star forcing order exists and every double-star forcing
order strictly exceeds its maximum with $a+b+2$. The primes in the
construction are unbounded by `Nat.exists_infinite_primes`.
The common-neighbor construction is stated in
`D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.exists_affine_labeling`.

The §3.9 audit has one validated registration for `AffinePalette.exists_affine_labeling`
and one unresolved registration for `AffinePalette.result`. The latter still needs
a source binding that preserves the unboundedness quantifiers, the common prime,
and both forcing legs. [Audit gap in issue #44357](https://github.com/the-omega-institute/trureturing/issues/44357#issuecomment-7716651419)

## Triage

The equality in Question 1.2 fails for each $t\geq4$. The separate clause
for $t=3$ with the star threshold at least the tree order lies outside
this result. [Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)

### What the settlement shows

The two designated slopes in each color force a common neighbor that
neither center can use. With zero slack, this obstructs every spanning
double star in the constructed host regardless of how the two leaf
counts are split. The stated split makes the comparison with the star
threshold work and gives distinct counterexamples for unbounded $p$.
The one-leaf equality in Theorem 3.1 concerns a disjoint range of
parameters. [Theorem 3.1](https://arxiv.org/html/2612.18292v1#S3.Thmtheorem1)

## ASSUMED-UNVERIFIED

The literature screen in the preregistration has limited coverage.
Priority among results outside that screen is unverified. [Issue #44357](https://github.com/the-omega-institute/trureturing/issues/44357)
