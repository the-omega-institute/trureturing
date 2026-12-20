---
slug: genkin-2026-layer-bound-width-39
bibkey: genkin2026boxfree
doi: 10.5281/zenodo.24928303
url: https://zenodo.org/records/24928303
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Hypergraphs/SteinerBurningFiveRoundBound
---

# Genkin’s layer bound at width 39

## Problem

Genkin asks in Question 8.3, “For which \(b\) is \(N(3,b)\) equal to the layer bound \(\lfloor6\binom b2/\lambda(3,b)\rfloor\)?” Width 39 is in the range 37 through 40 listed as open in v3. At width 39, the balanced label sizes are six and seven, three of each, giving \(\lambda(3,39)=3\binom62+3\binom72=108\). The layer bound is \(\lfloor6\cdot741/108\rfloor=41\). [§6, p. 9](https://zenodo.org/records/24928303/files/genkin-2026-box-free-colorings-v3.pdf#page=9) · [Question 8.3, p. 13](https://zenodo.org/records/24928303/files/genkin-2026-box-free-colorings-v3.pdf#page=13)

## Motivation

Each monochromatic rectangle determines a row pair, a column pair and a color. Two layers sharing such a rectangle create a box. At width 39 and height 41, the blocks for a label of maximum frequency would have to cover every column pair exactly once. Steiner triple systems provide an example of the same pair-covering property with blocks of size three. [Steiner triple systems](../D5/S3/Combinatorics/Hypergraphs/SteinerBurningFiveRoundBound.lean)

## Gap

The width-39 equality would require a box-free binary coloring at height 41. The Lean claim quantifies over functions from \(\mathrm{Fin}\,3\times\mathrm{Fin}\,39\times\mathrm{Fin}\,41\) to \(\mathrm{Bool}\). Box-freeness rules out two distinct rows, two distinct columns and two distinct layers whose eight cells share one Boolean color. Restriction to 41 layers transfers the obstruction to all larger heights.

## Route

Assign each column in each layer one of six labels by choosing a same-color row pair and recording its color. A label occurs at least \(\lceil39\cdot41/6\rceil=267\) times. Its columns in the 41 layers give blocks with sizes \(d_i\). The two-element subsets from different blocks are disjoint. They use at most \(\binom{39}{2}=741\) pairs in total.

Sum \(6d_i\le\binom{d_i}{2}+21\). Since \(6\cdot267=741+21\cdot41\), equality holds in each summand, forcing every block to have size six or seven. The 267 memberships give 20 size-six blocks and 21 size-seven blocks. All 741 pairs occur. At a fixed column the blocks through it cover the other 38 columns exactly once, so the numbers of incident blocks satisfy \(5s+6t=38\). The nonnegative solution has \(s=4\) and \(t=3\). Size-seven incidences count to \(39\cdot3=117\) by columns and \(21\cdot7=147\) by layers.

## Falsifier

A box-free function on the specified grid would falsify the result. The fixed-label packing must use a common row pair and common color across both layers, and pair coverage must hold for every pair of distinct columns for the local degree count to apply.

## Evidence

The declaration GenkinWidthThirtyNine.result has type ¬ claim and uses the pinned Mathlib backend. The earlier layer bound and the six-label reduction occur in Genkin’s paper. The width-39 obstruction uses the forced sizes and the resulting incompatible incidence counts. The preregistration records scoped readings of Genkin v3, related FlareZ123 material, OpenAlex citations and repository duplicates. [Lean proof](../D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.lean) · [§§2 and 6](https://zenodo.org/records/24928303/files/genkin-2026-box-free-colorings-v3.pdf#page=9) · [Issue 46024](https://github.com/the-omega-institute/trureturing/issues/46024)

## Triage

The layer bound is unattainable at width 39, giving \(N(3,39)\le40\). The exact height \(N(3,39)\) and the other open widths in Question 8.3 remain unresolved here.

## ASSUMED-UNVERIFIED

Priority beyond the scoped literature readings remains unverified. [Issue 46024](https://github.com/the-omega-institute/trureturing/issues/46024)
