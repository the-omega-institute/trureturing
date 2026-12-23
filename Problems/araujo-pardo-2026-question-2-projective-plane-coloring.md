---
slug: araujo-pardo-2026-question-2-projective-plane-coloring
bibkey: araujo2026moorelocating
doi: 10.48550/arXiv.2612.25442
url: https://arxiv.org/abs/2612.25442v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/FiniteGeometry/LocatingColoring/Pencils.exists_injective_lineColorProfile
---

# Araujo-Pardo et al. Question 2 on projective-plane colorings

## Problem

> Improve the bounds for both parameters when q ≥ 6.

The parameters are the locating and neighbor-locating chromatic numbers
of the point-line incidence graph $G_q$ of $PG(2,\mathbb F_q)$ for a prime
power $q$. Table 5 gives the upper bound $2q$ for both.
[Question 2 and Table 5, p. 17](https://arxiv.org/pdf/2612.25442v1#page=17) ·
[Library note](../Library/GraphMetrics/araujo2026moorelocating.md)

## Motivation

One proper coloring can witness both bounds. The locating test uses the
minimum distance to each occupied class. The neighbor-locating test uses
the set of occupied colors at distance one.
[Definitions, pp. 1–2](https://arxiv.org/pdf/2612.25442v1#page=1)

## Gap

Blázsik and Nagy establish an asymptotic partition-dimension upper bound
of $(4+o(1))\log_2 q$ using point and line pencils. Splitting each class
by the bipartition gives $\chi_{NL}\leq 2\operatorname{pd}$ for these
graphs. Their finite count in §3 has additional greedy-choice conditions.
The bound here gives an explicit improvement on $2q$ from order 33.
[Prior-art note](../Library/GraphMetrics/blazsiknagy2016partitionplanes.md)

## Route

Put $h=\lceil\log_2(q+1)\rceil$. On one side choose $4h+1$ points of
a base line. The non-base lines in their pencils are disjoint. Give a line
its pencil's private marker when its assigned bit is true. For each ordered
pair of distinct points with the first off the base, at least $4h$ joining
lines through the first point miss the second. A collision forces the bits
on these lines from the second point's profile, which is determined by
the complementary assignments. With $N=q^2+q+1$, there are at most
$2^{N-4h}$ colliding assignments per pair, and $N^2<2^{4h}$.

Each base point seeing a marker has a private one. Encode the other base
points by distinct binary words of length $h$, using up to $h$ reserved lines
in each of their pencils. Duality supplies the point colors. The disjoint
palettes give properness. A neighbor color present at just one of two
vertices of the same color gives minimum distance one at that vertex and
greater than one at the other.

## Falsifier

A same-colored pair with identical neighbor-color sets defeats a proposed
coloring. A field of order at least 33 for which every proper coloring
within the stated class count has such a pair would refute the upper bound.

## Evidence

The theorem `exists_coordinate_locating_coloring` counts only occupied fibers of a proper
`SimpleGraph.Coloring`. The graph on the paper's labels is isomorphic to
the incidence graph of Mathlib's field projective plane. The point
representatives are $[x:y:1]$, $[1:i:0]$ and $[0:1:0]$. The line
representatives are $[-m:1:-b]$, $[1:0:-i]$ and $[0:0:1]$. The map
preserves and reflects incidence by the dot-product-zero condition.
[Lean coordinate theorem](../D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates.lean) ·
[Preregistration #45806](https://github.com/the-omega-institute/trureturing/issues/45806)

## Triage

### What the settlement shows

For every finite projective plane of order $q\geq 33$, the same proper
coloring satisfies both predicates with at most $2(5h+2)<2q$ occupied
colors. At order at least 256 this also gives the registered bound
$2(2+16h)<2q$. Pencil collisions are bounded by an injection on finite
assignment sets. The binary repair on empty pencils preserves all
primary marker observations. These give a self-contained finite
threshold. The asymptotic coefficient from the Blázsik–Nagy transfer
is eight, compared with ten in the explicit bound here.

The portion of the published question for prime powers $6\leq q<33$
remains outside this result. The bound does not determine the exact
chromatic numbers.

## ASSUMED-UNVERIFIED

Publication priority for the explicit finite threshold beyond the cited
papers and the literature search recorded in the preregistration remains
unverified. [Preregistration #45806](https://github.com/the-omega-institute/trureturing/issues/45806)
