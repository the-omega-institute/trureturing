---
slug: aceska-lort-ripperger-wilcher-two-node-pentagon-count
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_minimum_lengths
---

# Minimum pentagon count for two-node ornaments

## Problem

Question 1.9 of Aceska, Lort, Ripperger and Wilcher asks for the least number
of disjoint directed cycles of a fixed length that form an ornament with a
specified number of attachment nodes. Take $L=5$ and $s=2$. The base ranges over
finite oriented DDM graphs of order $n$ with a specified consecutive DDM
labeling. The pentagon vertices use every label from $n+1$ through $n+5p$ once.
The unshifted weighted sum retains both original arc sets and labelings, is
oriented and DDM, and has cross arcs incident to exactly two distinct base
vertices.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.9](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9) ·
[Issue #44448](https://github.com/the-omega-institute/trureturing/issues/44448)

## Motivation

Two distinct attachment magnitudes must each balance the positive and negative
internal weights through sums of distinct ornament labels.

## Gap

The existing two-node result fixes the cycle count and minimizes the length. Its
one-cycle minimum of eight excludes a single pentagon. The two-cycle minimum of
four leaves feasibility at length five to be decided. Attainment at three
pentagons also requires a length-five witness.
[Question 1.10 dossier](aceska-lort-ripperger-wilcher-two-node-ornaments.md)

## Route

The weight at each cycle vertex is its predecessor label minus its successor
label. Each of the two magnitude classes has at least three vertices, since
both sign sides have equal label sums and the labels are distinct and positive.
This excludes zero and one pentagon. For two pentagons, balance forces the
total label sum to be even, whereas the consecutive labels sum to $10n+55$.

## Falsifier

An admissible attachment with fewer than three pentagons would contradict the
lower bound. A failure of either signed balance in the listed witness would
invalidate that certificate.

## Evidence

Take an edgeless base labeled $1,2$ and use the directed cyclic orders
$(3,7,4,5,6)$, $(8,12,9,10,11)$ and $(16,15,14,17,13)$.
The positive and negative label sums are each $30$ at magnitude $1$ and
each $45$ at magnitude $2$. The weighted-sum correspondence realizes the
attachment and applies the lower bounds at every admissible base order.
[Lean source](../D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.lean)

## Triage

The least count is three for $L=5$ and $s=2$.

## ASSUMED-UNVERIFIED

Priority beyond the versioned preprint and the cited repository sources is
unverified.
