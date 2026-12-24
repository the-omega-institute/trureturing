---
slug: aceska-lort-ripperger-wilcher-two-node-even-count
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnamentsEven.twoNode_even_minimum_count
---

# Minimum count for two-node ornaments of length twice an odd integer

## Problem

Question 1.9 of Aceska, Lort, Ripperger and Wilcher asks for the least number
of disjoint directed cycles of a fixed length that form an ornament with a
specified number of attachment nodes. Fix two attachment nodes and length
$L=2m$ for odd $m\ge 3$. The base ranges over finite oriented DDM graphs of
order $n$ with a specified consecutive DDM labeling. The $p$ cycles use every
label from $n+1$ through $n+2mp$ once. The unshifted weighted sum retains both
original arc sets and labelings, is oriented and DDM, and has cross arcs
incident to exactly two distinct base vertices.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.9](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9) ·
[Issue #44466](https://github.com/the-omega-institute/trureturing/issues/44466)

## Motivation

At each cycle vertex, its predecessor label minus its successor label gives
its internal weight. The two distinct attachment labels give the two possible
nonzero magnitudes. At each magnitude, the labels at positive-weight vertices
and the labels at negative-weight vertices must have equal sums.

## Gap

The minimum-length classification fixes the count and minimizes the length.
For Question 1.9 in this range, the witness must attain each prescribed length
$2m$. [Question 1.10 dossier](aceska-lort-ripperger-wilcher-two-node-ornaments.md)

## Route

Zero cycles cannot supply two attachment nodes. For one cycle, the sum of the
consecutive labels is
$\sum_{j=1}^{2m}(n+j)=2mn+m(2m+1)$, which is odd for odd $m$. Each magnitude
has an even total label sum because its two sign sides balance. Every cycle
vertex belongs to one of those two magnitude classes, so their totals would
make the full label sum even.

## Falsifier

An admissible attachment with zero or one cycle in the stated length range
would contradict the lower bound. A failure of either signed balance or of
consecutive label coverage in the construction would invalidate the witness.

## Evidence

Use the edgeless base labeled $1,2$, so $n=2$. Let $(z_j)_{j=0}^{m-1}$ list
the odd offsets in $0,\ldots,m-1$ in increasing order, followed by the even
offsets in decreasing order. In the first directed cycle, put label
$n+1+z_j$ at position $2j$ and label $n+1+m+z_j$ at the reflected position
$2m-1-2j$. The reflection takes the even positions to the odd positions, so
the two label assignments together cover $n+1$ through $n+2m$ once.

At odd position $2j+1$ the weight is $z_j-z_{j+1}$, with indices taken
cyclically. The magnitude is one at the turn from $m-2$ to $m-1$ and at
the wrap from $0$ to $1$. It is two within either run, and the even run has
at least two entries. At the reflected position the predecessor and successor
are exchanged and their labels both increase by $m$, so the weight changes
sign. Reflection therefore pairs the two signs at each of the magnitudes
$1$ and $2$.

For the second directed cycle, shift every label by $2m$ and reverse the cycle
orientation. The second interval follows the first, so together the cycles use
every label from $n+1$ through $n+4m$ once. A vertex with first-cycle weight $w$
has weight $-w$ at its shifted label. At a fixed magnitude, let $P$ and $N$ be
the first cycle's positive and negative label sums and let $c$ be their common
vertex count. The two combined sign sums are $P+(N+2mc)$ and $N+(P+2mc)$. The
weighted-sum correspondence realizes this balance by attaching at the base
labels $1$ and $2$.
[Lean source](../D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnamentsEven.lean)

## Triage

For every odd $m\ge 3$, the least count is two at $L=2m$ and $s=2$.

## ASSUMED-UNVERIFIED

Priority beyond the versioned preprint and the cited repository sources is
unverified.
