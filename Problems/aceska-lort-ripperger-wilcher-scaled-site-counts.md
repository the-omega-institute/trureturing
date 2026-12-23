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
positive site count. The attainment result here covers every positive multiple
of three for the specified base and ornament orders. It also treats the
edgeless zero-site boundary case of the Lean weighted-join relation at every order.
[Proposition 4.2](https://arxiv.org/html/2611.10196v1#S4.Thmtheorem2) ·
[Three-site threshold](https://github.com/the-omega-institute/trureturing/pull/40641)

## Route

A balanced occupied magnitude class has at least three vertices. Two
vertices would give one on each side with equal labels. Every vertex of
nonzero weight has an internal outgoing arc. Without one, the incoming sum
is either zero or exceeds the base order. Hence any $s$-site attachment uses
at least $3s$ internal arcs.

For $r\ge 1$, set $A=15r-14$ and $B=16r-15$. Dilate the directed cycles
$(4,5,7)$ and $(8,15,9,13,11,16)$ by each integer $d$ from $A$ through $B$.
Their predecessor-minus-successor weights scale by $d$, so the label sums
balance at $d$, $2d$ and $3d$ by $7+8=15$, $4+9=13$ and $5+11=16$,
respectively. The identity $16A-15B=1$ separates products with distinct
positive coefficients up to $16$. All active labels belong to $[4A,16B]$,
and all site magnitudes belong to $[1,3B]$. An edgeless base of order $n$
therefore supports the same copies when $3B\le n<4A$ and $16B\le n+k$.
Each unused label in $[n+1,n+k]$ goes on an isolated vertex.

The $r=0$ clause is the edgeless boundary case of Lean's
`WeightedSum.UnshiftedAttachment` relation, outside Question 1.11, which
requires positive site count and ornament order. Use the same consecutive
label intervals for the edgeless base and ornament at any orders $n$ and $k$.
All internal weights vanish, so there are no occupied sites, cross arcs, or
internal arcs.

## Falsifier

An original unshifted $s$-site attachment with fewer than $3s$ internal arcs
would refute the lower bound. A collision, a balance failure, or an
incorrect arc or site count anywhere in the quantified range would
invalidate the attaining construction.

## Evidence

The Lean theorem
`D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts`
proves the lower bound on all finite DDM bases, the positive-copy attainment
for the stated interval of base orders, and the zero-site case.
[Preregistered statement](https://github.com/the-omega-institute/trureturing/issues/40655#issuecomment-7452985660)

## Triage

### What the settlement shows

For $r\ge1$, choosing $n=3B$ gives the witness for $k\ge13B$. Choosing
$n=4A-1$ also covers all sites since $(4A-1)-3B=12(r-1)$. At this base
order, the exact arc minimum is $9r$ for every
$k\ge16B-(4A-1)=196r-183$. This sufficient order improves on $13B$ by
$12(r-1)$. The least attaining ornament order for general positive $r$
remains open. Exact minima for other site counts are outside the scope of
this result.

## ASSUMED-UNVERIFIED

Priority beyond the versioned source and the literature checks in issue
#40655 remains unverified.
