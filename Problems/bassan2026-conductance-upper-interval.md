---
slug: bassan2026-conductance-upper-interval
bibkey: bassan2026conductance
doi: 10.48550/arXiv.2612.13221
url: https://arxiv.org/abs/2612.13221v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Conductance/UpperInterval.no_attained_rational_min_in_open_gap
---

# Bassan–Simon–Skerman–Spiro Question 1.7 upper interval

## Problem

Question 1.7 in §1, p. 4 of *What are the Possible Values of the Conductance of a Graph?* asks about the open interval `(5/7, 3/4)` as one of two conductance intervals. This entry scopes the upper-interval subproblem only. The lower interval `(2/3, 5/7)` and the separate interval `(3/4, 1)` are outside this settlement. [Issue #42132](https://github.com/the-omega-institute/trureturing/issues/42132)

## Motivation

The source defines conductance as the minimum ratio of crossing edges to the smaller degree sum over nonempty proper vertex subsets. It gives conductance (5/7) for the five-clique with one edge removed and (3/4) for the five-clique. [arXiv v1, §1](https://arxiv.org/pdf/2612.13221v1#page=4)

## Gap

For every finite simple graph with at least two vertices and positive degree at every vertex, no nontrivial split attaining the minimum rational conductance has value strictly between `5/7` and `3/4`. The canonical declaration is `D5/S3/Combinatorics/Graph/Conductance/UpperInterval.no_attained_rational_min_in_open_gap`.

## Route

At minimum degree two, the absence of a cut of conductance at most (5/7) forces connectivity after deleting any single vertex. An ordering with connected prefixes and suffixes gives a density bound. Pairing consecutive vertices by decreasing degree bounds the average crossing count while controlling both side volumes. Direct arguments handle the remaining small orders. The leaf reduction leaves either a cut of conductance at most (5/7), a star, a triangle, or a five-clique. The last three have conductance (1), (1), and (3/4), respectively.

## Falsifier

A finite simple graph with positive degrees and an attained cut minimum strictly inside `(5/7, 3/4)` would refute the conclusion. A single cut in the interval would need a proof of minimality to supply such a graph.

## Evidence

The scoped Lean build checks the exclusion with `propext`, `Classical.choice`, and `Quot.sound`. The pre-registration records the upper interval, its source, and the project overlap search. A supplementary literature search using the title, arXiv identifier, and exact thresholds found the original question and the separate `(3/4, 1)` exclusion. The search found no proof or refutation of the selected interval. The source registration audit records an unresolved template binding. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/42132) · [Registration issue](https://github.com/the-omega-institute/trureturing/issues/42219)

## Triage

Theorem-level result for the upper interval of this Tier 1 question. The lower interval remains open. Disconnected graphs of positive degrees are included in the theorem and have conductance zero.

## ASSUMED-UNVERIFIED

Publication priority outside the sources searched remains unverified.
