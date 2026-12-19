---
slug: khamseh-safareh-2026-problem-9-2-three-color-star-dominant
bibkey: khamsehsafareh2026doublestars
doi: 10.48550/arXiv.2612.18292
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.exists_six_witness
---

# Khamseh–Safareh Problem 9.2, the star-dominant three-color clause

## Problem

Question 1.2 asks whether every double star with $1\le a\le b$ satisfies
$R^t_{t-1}(D(a,b))=\max\{R^t_{t-1}(K_{1,b+1}),a+b+2\}$ for $t\ge3$.
The final sentence of Problem 9.2 asks, in part, whether the answer is
negative for $t=3$ when the star threshold is at least $a+b+2$.
[Question 1.2](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem2) ·
[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2) ·
[Library note](../Library/EdgeLabeling/khamsehsafareh2026doublestars.md)

The host is a complete graph with each edge labeled from a three-element
palette. Labels may be unused. A copy is an injective vertex map that
preserves the center edge and both sets of pendant edges, all omitting one
common color. Additional host edges on the image are allowed.
[Definition 1.1](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem1)

## Motivation

When $R^3_2(K_{1,b+1})>a+b+2$, the proposed formula predicts a copy at
the star threshold even though the double star has fewer vertices.
The frozen `SixLeafWitness.exists_six_witness` avoids a spanning copy of
$D(6,6)$ on 14 vertices. For each eligible center pair, one common
neighbor in the omitted color suffices to prevent a spanning copy. The
same obstruction at a host with one spare vertex needs two common neighbors.

## Gap

A counterexample in this regime requires a host that forces the star in
every coloring and an explicit coloring of that same host that avoids
the double star. The family uses every $a\ge4$ with $b=2a+2$.
[Issue #44384](https://github.com/the-omega-institute/trureturing/issues/44384)

## Route

Set $m=a+1$, so $b+1=2m+1$. The exact star threshold $3m+2$ is the
equal-leaf, three-color case of Khamseh–Omidi, Theorem 2.5.
[Theorem 2.5 specialization](../Library/EdgeLabeling/khamsehomidi2012generalization.md)

The Lean proof uses the three-part route recorded in issue #44384. On
$3m+2$ vertices some raw color degree at any chosen vertex is at most
$m$, leaving at least $2m+1$ neighbors after omission. On $3m+1$ vertices,
three parts of size $m$ and one extra vertex give all three raw color
degrees exactly $m$ at each vertex. Edges within a part or from it to the
extra vertex take the part's color. Edges between two parts take the
third color. The same example restricts to all smaller complete hosts.
[Three-part proof](https://github.com/the-omega-institute/trureturing/issues/44384#issuecomment-7716018707) ·
[Lemma 2.1](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem1)

On $3a+5$ vertices, use residues modulo 16 and color differences between
classes by the cubic cosets of the field of 16 elements. Within a class,
use color zero. An eligible pair of centers in distinct classes has
exactly two common classes of omitted-color neighbors. A pair in the
same class has five. Each class is nonempty. Two common neighbors in
these classes cannot be used by either center or as any leaf of the
double star, but the host has room for only one unused vertex.
[Greenwood–Gleason, Section 4, Theorem 4](https://doi.org/10.4153/CJM-1955-001-4)

## Falsifier

A forcing order below $3a+5$, an avoiding star coloring at $3a+5$, or a
color-omitting double-star embedding into the residue-class construction
would contradict the corresponding clause of the family.

## Evidence

`OneOmissionStar.star_threshold` identifies the least forcing order for
$K_{1,2m+1}$ as $3m+2$, using `AffinePalette.Forces 3` on Mathlib's
`starGraph` centered at the `Unit` vertex of `Unit ⊕ Fin (2 * m + 1)`.
For every $a\ge4$, `StarDominantThreeColor.star_dominant_counterexamples`
sets $m=a+1$, proves $3a+5>a+b+2$, and constructs a labeling of
$K_{3a+5}$ with no `AffinePalette.HasCopy` of
`AffinePalette.doubleStar a (2 * a + 2)`. Restricting that labeling to
smaller complete hosts preserves avoidance, so every forcing order for
the double star is at least $3a+6$.

## Triage

The family gives a negative answer in the star-dominant three-color
regime. The statement concerns the existence of counterexamples and
leaves the classification for other leaf counts outside its scope.

## ASSUMED-UNVERIFIED

Literature coverage for the unbalanced counterexample family is incomplete.
Khamseh–Omidi and the earlier Chung–Chung–Liu result cited there concern
star thresholds. Khamseh–Safareh pose the double-star question, and
Greenwood–Gleason supply the 16-vertex coloring. Priority for the uniform
family $b=2a+2$, $a\ge4$, remains unverified beyond the literature
screen recorded for this question. [Issue #44384](https://github.com/the-omega-institute/trureturing/issues/44384)
