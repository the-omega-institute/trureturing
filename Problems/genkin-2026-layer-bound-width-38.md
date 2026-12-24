---
slug: genkin-2026-layer-bound-width-38
bibkey: genkin2026boxfree
doi: 10.5281/zenodo.24928303
url: https://zenodo.org/records/24928303
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine
---

# Genkin’s layer bound at width 38

## Problem

Genkin’s Question 8.3 asks for which widths \(b\) the maximum box-free height \(N(3,b)\) equals the layer bound \(\lfloor6\binom b2/\lambda(3,b)\rfloor\). Version 3 lists width 38 among the open cases. The six balanced label sizes are four sixes and two sevens, giving \(\lambda(3,38)=4\binom62+2\binom72=102\). The layer bound is \(\lfloor6\cdot703/102\rfloor=41\). [§6, p. 9](https://zenodo.org/records/24928303/files/genkin-2026-box-free-colorings-v3.pdf#page=9) · [Question 8.3, p. 13](https://zenodo.org/records/24928303/files/genkin-2026-box-free-colorings-v3.pdf#page=13)

## Motivation

Two layers sharing a monochromatic rectangle in the same color form a box. At width 39 this reduces the equality question to a packing in which every column pair must occur. At width 38 up to four pairs may be missing, and the bound on intersections with other blocks constrains the packing. [Width-39 proof](../D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.lean)

## Gap

Equality at width 38 requires a box-free binary coloring at height 41. The Lean claim quantifies over functions from \(\mathrm{Fin}\,3\times\mathrm{Fin}\,38\times\mathrm{Fin}\,41\) to \(\mathrm{Bool}\). A box consists of two distinct coordinates on each axis, with all eight cells sharing one color when monochromatic.

## Route

Choose a same-color row pair at each column of each layer. One of the six labels occurs at least \(\lceil38\cdot41/6\rceil=260\) times. Its columns in the 41 layers form blocks of sizes \(d_i\), with each column pair occurring at most once. Summing \(6d_i\le\binom{d_i}{2}+21\) and using the budget of 703 pairs forces exactly 260 incidences. The sum of the nonnegative costs \(\binom{d_i}{2}+21-6d_i\) is at most four.

The blocks through a column cover disjoint sets of other columns. This bounds replication by eight, and a pair of replication-eight columns would require more than four cost units. Each block meets at most 40 other blocks, one column at a time. With the replication deficits relative to seven, this bounds the block sizes by seven. There are at most eight incidences with uncovered pairs, forcing each column to occur six or seven times and exactly six columns to occur six times.

Each size-seven block contains at least two replication-six columns. Each of the fifteen pairs among those columns can occur at most once. A block containing \(k\ge2\) of the columns accounts for \(k\le 1+\binom{k}{2}\) incidences, and the pair budget also bounds the number of size-seven blocks by fifteen. The total is at most 30. At each replication-six column the number of incident size-seven blocks is at least seven minus the number of uncovered incident pairs. Summing gives at least 34 incidences.

## Falsifier

A box-free function on the specified grid would falsify the result. The packing uses a fixed row pair and common color across all layers.

## Evidence

The Lean theorem `GenkinWidthThirtyEight.result` has type `¬ claim`. A separate Lean calculation evaluates the layer-bound formula from §6. [Lean proof](../D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.lean) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/46048)

## Triage

Restriction to 41 layers transfers the obstruction to every larger height, so \(N(3,38)\le40\). The exact height and the parameter-general question remain open in this formalization.

## ASSUMED-UNVERIFIED

Priority beyond the scoped literature search is unverified. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/46048)
