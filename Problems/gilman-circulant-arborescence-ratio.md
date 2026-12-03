---
slug: gilman-circulant-arborescence-ratio
bibkey: gilman2026arborescences
doi: 10.48550/arXiv.2612.00800
url: https://arxiv.org/abs/2612.00800v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.result
  - D5/S3/Combinatorics/Graph/DirectedAllMinorsMatrixTree
---

# Gilman's circulant arborescence ratio

## Problem

For each order \(n\ge7\), let \(C_n\) be the simple undirected circulant
with steps \(\pm1,\pm2,\pm3\). For a connected simple even-degree graph
\(H\) of order \(n\), let \(R(H)\) be its greatest divided by its least
rooted in-arborescence count over all Eulerian orientations.
Gilman's Question 4.5 asks

> Does this maximize \(\frac{\operatorname{maxarb}(H)}{\operatorname{minarb}(H)}\) as a function of the number of vertices?

The comparison is \(R(H)\le R(C_n)\).
[Question 4.5](https://arxiv.org/html/2612.00800v1#S4.Thmthm5)

## Motivation

The directed matrix-tree formula expresses the count at a chosen root
as the determinant of a reduced out-Laplacian. Balance identifies its
symmetric part with half the grounded undirected Laplacian and permits
a lower bound uniform over the orientation class.
[Directed matrix-tree formula](../D5/S3/Combinatorics/Graph/DirectedAllMinorsMatrixTree.lean) ·
[Bandekar et al., Theorem 3.6](https://doi.org/10.37236/13517)

## Gap

Theorem 1.8 gives an exponential lower bound on \(R(C_n)\) by comparing
particular circulant orientations. The extremality question compares
actual extrema over all Eulerian orientations at the same order.
[Theorem 1.8](https://arxiv.org/html/2612.00800v1)

## Route

Use the 24-vertex cycle of twelve junctions with a private midpoint on
a second route at each bond. Each junction has degree four and each
midpoint degree two. The orientation with both routes forward has
2048 trees at vertex zero. The orientation with only the direct routes
forward has 12. For each Eulerian orientation of \(C_{24}\) with count
\(a\), the parent-choice injection gives \(a\le3^{23}\). The grounded
incidence Gram identity and Ostrowski–Taussky give
\(2^{23}a\ge 5284358088818688\). Integer triangular certificates verify
the three cofactor determinants. Hence
\[
R(C_{24})\le\frac{9565938}{64009}<\frac{512}{3}\le R(H).
\]
[Ostrowski–Taussky lemma](../D5/S3/Zeros/GRH/Lib/General/Analysis/OstrowskiTaussky.lean)

## Falsifier

A single eligible graph of an eligible order with strictly larger
ratio suffices. The two orientations of the 24-vertex competitor and
the bounds valid for every circulant orientation supply this instance.

## Evidence

Lean proves `result : ¬ extremaClaim` and verifies the rooted counts,
the circulant bounds, positivity, and attainment of the extrema. The three cofactor computations
reduce to triangular diagonal products over the integers.
[Formal proof](../D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.md)

## Triage

At order 24, orientation variability from the two routes per bond
exceeds the upper bound across all orientations of the six-neighbor
circulant. The competitor has degrees two and four. Determining the
maximum among 6-regular competitors and determining the unrestricted
maximizer remain open here. The proof leaves Gilman's stated
circulant asymptotic lower bound intact.

## ASSUMED-UNVERIFIED

The literature screen found no prior settlement within the sources
searched. Publication priority remains unverified.
[Scope of the literature search](https://github.com/the-omega-institute/trureturing/issues/38746)
