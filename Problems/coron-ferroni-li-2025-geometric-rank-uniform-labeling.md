---
slug: coron-ferroni-li-2025-geometric-rank-uniform-labeling
bibkey: coronferronili2025chowpolynomials
doi: null
url: https://arxiv.org/abs/2511.13819v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Matroids/JohnsonWakefieldRankThreeMoebius.result
  - D5/S3/Combinatorics/Matroids/BrokenCircuits/Cancellation.alternating_spanning_sum_eq_actual_nbc_base_sum
---

# Coron–Ferroni–Li Question 8.3

## Problem

> **Question 8.3.** Let L be a geometric lattice. If L is rank-uniform, does there exist a total order ◁ on At(L) such that (L, λ◁) is a monotonic rank-uniform labeled poset?

Here Proposition 8.2 takes the least atom, in the chosen total order, whose join with the lower element of a cover is its upper element. The question is in Section 8.1, p. 40 of arXiv:2511.13819v2. [Source](https://arxiv.org/pdf/2511.13819v2#page=40) · [Preregistration #45567](https://github.com/the-omega-institute/trureturing/issues/45567)

## Motivation

The flat-lattice rank and incidence-polynomial problem in `JohnsonWakefieldRankThreeMoebius.result` concerns nonzero J-Möbius evaluation at minus one under finite rank-three, connected and nonmodular hypotheses. The arbitrary-order matroid result `alternating_spanning_sum_eq_actual_nbc_base_sum` identifies the alternating spanning-subset sum with the sum over actual no-broken-circuit bases for finite ordered carriers. These existing results concern matroid incidence data and order-sensitive combinatorial statistics. Question 8.3 instead requires simultaneous local edge-label constraints at equal ranks, including equality of descent counts. [Rank-three Möbius result](../D5/S3/Combinatorics/Matroids/JohnsonWakefieldRankThreeMoebius.lean) · [Broken-circuit cancellation](../D5/S3/Combinatorics/Matroids/BrokenCircuits/Cancellation.lean)

## Gap

| Source clause | Lean counterpart |
| --- | --- |
| Finite geometric lattice of arbitrary rank | Any `L : Type` with lattice, bounded order, finite carrier and natural-number grading normalized at minimum elements. `CFL.Geometric L` asserts an order isomorphism to the flat lattice of a matroid on a finite carrier. |
| Unlabeled rank-uniformity | `CFL.RankUniform` compares `CFL.whitney` for every pair of equal-grade elements and every positive natural rank increment. |
| Atom set and arbitrary total order | `CFL.Atom L` is the subtype-like structure of elements satisfying `IsAtom`. The claim existentially quantifies a `LinearOrder` on this atom type, independently of the lattice order. |
| Proposition 8.2 label | `CFL.EdgeLabel` labels each cover with an atom. `CFL.MinimumAtomLabel` requires the join to equal the target and minimality among all atoms with that join. This determines the label uniquely for each order. |
| Ordinary EL | `CoronFerroniLi.CoverEL` requires a unique weakly rising saturated chain in each interval, with lexicographically minimal word. |
| Width, local index and descent | `CFL.outgoing` is the set of distinct labels above the source. `CFL.index` counts the strictly smaller labels there plus one. `CFL.descentSet` filters the distinct labels above the target by strict comparison with the current label. `CoronFerroniLi.coverWidth` counts upper covers at each index and is zero for absent indices. |
| Monotonic rank-uniform labeling | `CoronFerroniLi.CoverUMEL` conjoins EL, equality of widths at equal source ranks, equality of descents at equal source ranks and indices, and weakly increasing descents across indices at equal source rank. The width at index zero is automatically zero. |
| Refutation | The designated theorem has type `¬ claim`, where `claim : Prop` is the universal-existential statement above. |

## Route

Use the rank-four lattice of affine subspaces of the eight points of binary affine three-space, including the empty flat. The finite incidence model constructs a Mathlib matroid with an order isomorphism between the model and its flats. The Whitney rows above ranks zero through four, for positive increments within range, are (8, 28, 14, 1), (7, 7, 1), (3, 1), (1), and the empty row. Increments beyond the top are zero. Thus rank-uniformity follows.

Fix any total order on the atoms. Let a, b, c be its first three points, x their binary sum, and y outside the affine plane through a, b, c. The singleton sources x and y and their joins with c give covers whose minimum-atom label is c, whose local index is three, and whose source ranks are one. Joining the line xc with either earlier point a or b gives the same plane. Joining the line yc with each earlier point gives distinct planes. Hence the sets of smaller outgoing labels have cardinalities one and two, respectively.

## Falsifier

Uniform descent requires equal counts at equal source rank and equal local index. The pair of covers violates that requirement for every order, including every label function obeying Proposition 8.2. Proposition 8.2 supplies ordinary EL in the literature. The negation is proved through uniform descent, so its proof needs neither the general EL theorem nor a positive check of uniform width and monotonicity.

## Evidence

The Lean result exhibits the finite geometric witness and the two covers for each atom order. The Whitney count theorem supplies rank-uniformity for every positive rank increment. [Lean source](../D5/S3/Combinatorics/Poset/UMEL/CoronFerroniLiQuestion83Refutation.lean)

### Prior results

Al Aithan, arXiv:2609.30323v1, Theorems 6.4 and 6.5, p. 16, constructs UMEL-labelings for rank-three posets under conditions on increasing counts of previously present rank-two covers. In a rank-three geometric lattice distinct atoms share their rank-two join, so the greedy construction applies to Question 8.4 and the rank-three restriction of Question 8.3, using the reduction between the two questions in the original paper. Figures 2 and 4 of Al Aithan have rank four with two and three atoms, respectively, and Figure 12 has rank three with disjoint rank-two cover sets for two atoms; their geometries do not meet Question 8.3's hypothesis. [Al Aithan](https://arxiv.org/pdf/2609.30323v1#page=16) · [CFL reduction](https://arxiv.org/pdf/2511.13819v2#page=40)

CFL Theorem 1.7 concerns supersolvable semimodular rank-uniform lattices with a modular-chain labeling. The rank-four binary affine lattice has parallel disjoint planes, which prevent a coatom from being left modular. Theorem 1.8 and the adjacent work of Brändén–Saud Maia Leite (arXiv:2508.13810v3) and Brändén–Vecchi (arXiv:2509.17852v3) address real-rootedness and total nonnegativity for affine geometries. These conclusions do not settle the minimum-atom order requirement. [CFL §6](https://arxiv.org/pdf/2511.13819v2#page=29) · [Brändén–Saud Maia Leite](https://arxiv.org/pdf/2508.13810v3#page=8) · [Brändén–Vecchi](https://arxiv.org/pdf/2509.17852v3#page=22)

## Triage

This settles the unrestricted Question 8.3 through failure of uniform descent in rank four. The failure comes from earlier atoms producing either one or two next labels according to whether their joins with the line coincide. The rank-three case is covered by the cited positive result. The obstruction applies to Proposition 8.2 labelings. Existence of a UMEL-labeling from another family on this witness and the separate Question 8.1 remain outside this settlement.

## ASSUMED-UNVERIFIED

The literature screen covers the indices and versions recorded in #45567. The citing records from the inaccessible citation-list APIs remain unverified. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/45567)
