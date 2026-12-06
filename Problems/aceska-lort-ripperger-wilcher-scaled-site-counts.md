---
slug: aceska-lort-ripperger-wilcher-scaled-site-counts
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts
---

# Eventual arc minima for site counts divisible by three

## Problem

Question 1.11 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments* asks for the
minimum internal arc count in an ornament of given order and site count.
Use the original unshifted weighted join. The finite oriented base has a
consecutive difference distance magic labeling by $1,\ldots,n$. The
ornament labels are $n+1,\ldots,n+k$. A nonzero internal ornament weight
induces one cross arc at the base label equal to its magnitude. The two
sign classes at that magnitude must have equal label sums.
[Question 1.11](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11) ·
[Definitions 1.4 and 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4)

## Motivation

The universal lower bound on internal arcs follows from the balance at each
occupied site and the consecutive label ranges. Attainment tests whether many
copies of a small ornament can share one base without label collisions.

## Gap

Proposition 4.2 gives zero-arc ornaments for the generalized sum. The original
sum gives a different minimum, and the exact three-site threshold treats one
positive site count. The slice here quantifies over all positive multiples of
three and all ornament orders in the displayed range.
[Proposition 4.2](https://arxiv.org/html/2611.10196v1#S4.Thmtheorem2) ·
[Three-site threshold](https://github.com/the-omega-institute/trureturing/pull/40641)

## Route

A balanced occupied magnitude class has at least three vertices. Two
vertices would give one on each side with equal labels. Every vertex of
nonzero weight has an internal outgoing arc. Without one, the incoming sum
is either zero or exceeds the base order. Hence any $s$-site attachment uses
at least $3s$ internal arcs.

For $r\ge 1$, set $B=16r-15$. Dilate the directed cycles $(4,5,7)$ and
$(8,15,9,13,11,16)$ by each integer $d$ from $15r-14$ through $B$. Their
predecessor-minus-successor weights scale by $d$, so the label sums balance
at $d$, $2d$ and $3d$ by $7+8=15$, $4+9=13$ and $5+11=16$, respectively.
The identity $16(15r-14)-15B=1$ separates products with distinct positive
coefficients up to $16$. All active labels belong to $[3B+1,16B]$ and all
site magnitudes belong to $[1,3B]$. Use the edgeless base of order $3B$ and
fill each unused ornament label with an isolate, including every label
above $16B$ through $3B+k$.

## Falsifier

An original unshifted $s$-site attachment with fewer than $3s$ internal arcs
would refute the lower bound. A collision, a balance failure, or an
incorrect arc or site count anywhere in the quantified range would
invalidate the attaining construction.

## Evidence

The Lean theorem
`D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts`
proves the lower bound on all finite DDM bases and attains $9r$ internal
arcs on an edgeless base for every $r\ge1$ and $k\ge13(16r-15)$.
[Issue #40655](https://github.com/the-omega-institute/trureturing/issues/40655)

## Triage

The least order of attainment for general $r$ and the minima for other
site counts remain outside this result.

## ASSUMED-UNVERIFIED

Priority beyond the versioned source and the literature checks in issue
#40655 remains unverified.
