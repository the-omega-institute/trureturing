---
slug: khamseh-safareh-balanced-double-star-minimum
bibkey: khamsehsafareh2026doublestars
doi: 10.48550/arXiv.2612.18292
url: https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness
---

# The least balanced double star with chromatic Ramsey excess

## Problem

Amir Khamseh and Mohammad Hassan Safareh ask in the first sentence of Problem
9.1 of *On (t−1)-chromatic Ramsey number of double stars*:

> Find the least $a$ with $R^{3}_{2}(D(a,a))>2a+2$; it satisfies
> $2\leq a\leq10$, where $a\geq2$ follows from Theorem 3.1.

The domain is $a\geq1$. The graph $D(a,a)$ has two adjacent centers with
$a$ leaves each. A color-omitting copy preserves its edges and uses at most
two of the three host colors.
[Problem 9.1](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1) ·
[Library note](../Library/EdgeLabeling/khamsehsafareh2026doublestars.md)

## Motivation

The double star has $2a+2$ vertices, so a copy at that host order spans the
host. The Ramsey number exceeds the host order exactly when some coloring
avoids every such copy. The first sentence asks when this excess first occurs.

## Gap

Theorem 3.1 settles the one-leaf case, and the source supplies an avoiding
coloring for ten leaves. The minimum requires excluding each smaller
positive leaf count below an attained bound.
[Preregistered scope and literature search](https://github.com/the-omega-institute/trureturing/issues/44255)

## Route

At the spanning order, Lemma 2.2 identifies a copy from two distinct
centers and an omitted color. The center edge uses a different color,
the two degrees in the omitted color are at most $a$, and the
omitted-color neighbor sets are disjoint.

There is a copy in every coloring for one and two leaves by degree arguments.
For three, four, and five leaves, a normalized avoiding coloring would
satisfy the corresponding finite clause formula. Resolution derives a
contradiction. At five leaves the clauses range over ten ordered root-degree
partitions. For the partition $(3,3,5)$, the three colors of edge $(1,4)$
and the three colors of edge $(1,7)$ within the color-zero branch of
$(1,4)$ give five exhaustive cases. An avoiding coloring on fourteen
vertices attains six.

## Falsifier

A three-coloring at $2a+2$ vertices for $1\leq a<6$ that fails the
center-pair criterion for every omitted color and pair would contradict
the lower bound. A valid color-omitting spanning copy in the proposed
fourteen-vertex witness would invalidate that attainment proof.

## Evidence

The declaration Problem91.result states that six is the least member
of avoidingLeafCounts. The set requires $a\geq1$ and an actual
three-coloring with no color-omitting spanning copy. The project uses the
ordinary embedding criterion for both exclusions and attainment.

The §3.9 audit has six validated registrations and 52 unfinished
registrations. The disclosure lists the affected declarations, source binding
gaps, and available diagnostics.
[Registration disclosure](https://github.com/the-omega-institute/trureturing/issues/44255#issuecomment-7716134593)

## Triage

### What the settlement shows

The minimum in the first sentence of Problem 9.1 is six. At the spanning
order there are exactly $2a$ vertices besides the centers. For a fixed
omitted color, a pair of centers works precisely when their edge avoids
that color, each has degree at most $a$ in that color, and they have no
common neighbor in that color. Every remaining vertex must become a leaf
of one center. The vertices forbidden at one center must go to the other,
and the degree bounds permit filling both sets to size $a$.

Degree arguments give a copy for $a=1,2$, and checked certificates exclude
avoiding colorings for $a=3,4,5$. For $a=5$, normalization gives a positive
ordered triple of root color-degrees summing to $11$. The certificates
cover exactly $(1,1,9)$, $(1,2,8)$, $(1,3,7)$, $(1,4,6)$, $(1,5,5)$,
$(2,2,7)$, $(2,3,6)$, $(2,4,5)$, $(3,3,5)$, and $(3,4,4)$. The certificate
for $(3,3,5)$ covers all three colors of edge $(1,4)$, splitting its
color-zero case by the three colors of edge $(1,7)$. On fourteen vertices,
each color in the six-leaf witness joins every pair by an edge or a
two-edge path, so every candidate fails the center criterion.

For the equality question in the second sentence, the minimum proof gives
$R^3_2(D(a,a))=2a+2$ for $2\leq a\leq5$ and strict excess at $a=6$.
For $a>6$, the theorem `exists_no_spanning_copy` in `BlowupLowerBound`
supplies strict excess, completing the equality classification together
with these lower cases.
[Blow-up theorem](../Blueprint/D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.md)

## ASSUMED-UNVERIFIED

The bounded literature search does not establish publication priority.
