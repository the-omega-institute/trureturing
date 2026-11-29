---
slug: alsinai-ahmed-barbell-lower-detour-number
bibkey: alsinai2026detour
doi: 10.48550/arXiv.2611.26653
url: https://arxiv.org/abs/2611.26653v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Barbell/DetourDistance.lower_detour_different_distance
---

# The Lower Detour Different-Distance Number of Symmetric Barbells

## Problem

Ammar Alsinai and Hanan Ahmed state Problem 4.3 on page 13 of
*Detour different-distance sets in graphs*.

> Determine ddD for lollipops, barbells and tadpoles, and both numbers for grids, sunlets, snakes and generalized Petersen graphs.

Here the subscript in $\mathrm{dd}_D$ denotes detour distance. The barbell
clause concerns the lower number for the equal-clique family of Theorem 2.8.
Write $d=m-1\ge 2$ for the number of nonattachment vertices in each clique
of order $m$, and $L=n+1\ge 1$ for the number of bridge edges when the
joining path has $n$ interior vertices. Detour distance is the length
in edges of a longest simple path, with zero on the diagonal. A detour
different-distance set is nonempty and proper, and each outside vertex
has distinct detour distances to distinct members. The lower number is
the minimum order among such sets maximal under inclusion.
[Source and verified locator](../Library/FiniteGeometry/alsinai2026detour.md)

## Motivation

Theorem 2.8 gives the upper number $n+2=L+1$. The lower number determines
the smallest size at which a detour different-distance set can be maximal
under inclusion.

## Gap

The paper leaves the lower number for barbells in Problem 4.3. The
preregistration records the literature and repository search for an existing
settlement. [Issue #35707](https://github.com/the-omega-institute/trureturing/issues/35707)

## Route

1. Separate the bridge edges by cuts. A simple path crosses each
   endpoint-separating cut once. A path between distinct endpoints in an end
   clique can use all $d+1$ clique vertices, contributing $d$ edges. Full
   clique portions concatenate with the bridge subpath at the attachments.
   Between distinct vertices in the same clique the detour has length $d$.
2. A proper detour different-distance set selects at most one nonattachment
   vertex per clique, since every vertex outside a pair of nonattachment
   vertices from that clique sees the pair at equal detour distance. Label
   the left and right selections $-d$ and $L+d$, and label bridge vertices
   by $0,\ldots,L$. An outside nonattachment vertex on the left sees a tie
   exactly when both $-d$ and $0$ are selected. The right-side tie is between
   $L$ and $L+d$. An outside bridge vertex at $k$ sees distances $|k-x|$
   to selected labels $x$, so a tie between distinct $x,y$ requires
   $2k=x+y$.
3. Generate the empty bridge selection, singletons, and all progressions
   $a,a+q,\ldots,a+hq$ with $q$ positive and odd, $h\ge 1$,
   $a\ge 0$, and $a+hq\le L$. In any midpoint-closed bridge selection,
   consecutive gaps are odd. In a consecutive triple, the midpoint of
   the outer terms lies between them and must equal the middle term.
   Thus all consecutive gaps are equal. The formal proof applies the
   existing lollipop progression lemma after shifting the bridge indices
   by one.
4. Independently adjoin or omit the two side labels. Retain each nonempty
   candidate that avoids the two endpoint pairs and contains every
   integral bridge midpoint of two of its labels. Discard candidates
   strictly contained in another retained candidate. Each admissible
   extension lifts to a graph extension that keeps the already selected
   representatives, and compression takes strict graph extensions to
   strict label extensions. Cardinalities are preserved. The entire
   bridge is feasible, so the minimum over the surviving candidates is
   attained.

## Falsifier

A native path longer than the stated detour, a maximal graph set below
the arithmetic minimum, or the absence of a maximal graph set attaining
that minimum would refute the corresponding claim. Maximality ranges
over all admissible supersets.

## Evidence

The pinned Mathlib build proves
`IsLeast (maximalOrders d L) (arithmeticNumber d L)` for every natural
$d,L$ with $2\le d$ and $1\le L$. The statement ID is
`sha256:56489e2a55826a4927f648ff7b499f10bb297a861233cdee1192f340318107b6`.
[Definitions](../D5/S3/Combinatorics/Graph/Barbell/Definitions.lean) ·
[Lean proof](../D5/S3/Combinatorics/Graph/Barbell/DetourDistance.lean)

## Triage

`theorem`

### What the settlement shows

The exact lower number is the least order of an inclusion-maximal
arithmetic candidate from the progression and side-label construction.
The correspondence identifies the full set of maximal orders and
accounts for both attainment and the lower bound. The settlement covers
the symmetric barbell clause.
[Settling theorem](../D5/S3/Combinatorics/Graph/Barbell/DetourDistance.lean)

## ASSUMED-UNVERIFIED

Priority beyond the literature searched for the preregistration remains
unverified. [Literature search scope](https://github.com/the-omega-institute/trureturing/issues/35707)
