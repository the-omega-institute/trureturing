---
slug: bassan2026-conductance-lower-interval
bibkey: bassan2026conductance
doi: 10.48550/arXiv.2612.13221
url: https://arxiv.org/abs/2612.13221v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Conductance/UpperInterval.no_attained_rational_min_in_open_gap
---

# Bassan–Simon–Skerman–Spiro Question 1.7 lower interval

## Problem

Question 1.7 in §1, p. 4 of *What are the Possible Values of the Conductance of a Graph?* asks whether graph conductance avoids both open intervals `(2/3, 5/7)` and `(5/7, 3/4)`. This entry covers the first interval. [Question 1.7](https://arxiv.org/html/2612.13221v1#S1.Thmthm7) · [Issue #42266](https://github.com/the-omega-institute/trureturing/issues/42266)

## Motivation

The paper defines graph conductance as the minimum over nonempty proper vertex subsets of the number of crossing edges divided by the smaller of the two sides’ degree sums. Both endpoints occur. The four-clique has conductance `2/3`, and the five-clique with one edge removed has conductance `5/7`. [arXiv v1, §1](https://arxiv.org/html/2612.13221v1#S1.Thmthm7)

## Gap

For every finite simple graph with at least two vertices and positive degree at each vertex, no nontrivial split `S` has rational conductance at most that of every nontrivial split `T` and strictly between `2/3` and `5/7`. A nontrivial split has two nonempty sides. Disconnected graphs are included and have minimum zero.

## Route

1. A connected component gives a zero cut if the graph is disconnected. For a connected graph with a leaf, pass to the graph with the leaf deleted and lift a cut of conductance at most `2/3` by placing the leaf on its neighbor’s side. The leaf cases reduce the classification to stars and graphs of minimum degree at least two.
2. With minimum degree at least two, absence of a cut of conductance at most `2/3` forces connectivity after deleting any vertex. An ordering with connected prefixes and suffixes, split at the half-volume pivot, gives `2m ≥ 6n − 14` for `n` vertices and `m` edges.
3. Weighted rounding starts every vertex label at one half and preserves the degree-weighted sum `m` during pair rounding. Round nonadjacent pairs until the fractional support is a clique, then control the fractional cut objective with the potential `∑ xᵥ(1 − xᵥ)`. If one fractional label remains, compare both integral cuts using their actual smaller side volumes. This yields a cut of conductance at most `2/3` when `2m ≥ 4Δ + 3(ω − 1)`, where `Δ` is the maximum degree and `ω` the clique number.
4. If the rounding inequality fails and `n ≥ 7`, the density and clique edge bounds restrict the degree profiles to orders at most `18`. Group the remaining vertices by membership in a maximum clique and adjacency to a chosen maximum-degree vertex. The finite certificate selects degree-sorted prefixes from the two clique groups and the outside neighbors, with the option of including the chosen vertex. The graph correspondence realizes this choice as a nontrivial cut whose smaller side has volume at most six times the number of edges forced inside it by the clique and the chosen vertex. This implies conductance at most `2/3`.
5. Direct small-order analysis leaves the triangle, the five-clique with one edge removed, and the five-clique. Their minima are `1`, `5/7`, and `3/4`, respectively. Stars have minimum `1`. A cut at most `2/3` or one of these exact minima excludes the open interval.

## Falsifier

A finite simple graph with at least two vertices and no isolated vertices would refute the target if a nontrivial split attained its minimum with conductance strictly in `(2/3, 5/7)`. The witness must certify minimality over every nontrivial split.

## Evidence

Lean checks the exclusion in `D5/S3/Combinatorics/Graph/Conductance/LowerInterval.no_attained_rational_min_in_open_gap`. Its axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. [Lean theorem](../D5/S3/Combinatorics/Graph/Conductance/LowerInterval.lean)

## Triage

Theorem-level result for the lower interval of this Tier 1 question.

## ASSUMED-UNVERIFIED

Publication priority outside the sources searched remains unverified.
