---
slug: lei-liu-magnant-shi-2017-tournament-total-rainbow
bibkey: lei2018totalrainbow
doi: 10.1016/j.dam.2017.10.016
url: https://arxiv.org/abs/1701.04283v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.result
---

# Even total rainbow connection in tournaments

## Problem

Problem 20, p. 16 of the versioned preprint, asks whether there is a
tournament of order $n$ with total rainbow connection number $k$ for some
even $k$ satisfying $4\le k\le 2n-4$, and asks the corresponding question
for the strong number.

## Motivation

Theorem 19 gives a construction for odd values. A single tournament with
both minima equal to six answers both even-value existence questions.

## Gap

A strong six-colouring proves the two upper bounds. The lower bound
must exclude ordinary total rainbow connection for every colouring
with at most five colours. It must allow arbitrary simple directed
paths before applying the consequence of the palette-size bound.

## Route

| Source clause | Lean counterpart |
| --- | --- |
| Some tournament of order $n$ | An existential relation on `Fin n` satisfying `LinkIrregularTournamentExistence.IsTournament`. |
| Strongly connected digraph | `DirectedPath R u v` is inhabited for every ordered pair. An empty tail covers the case $u=v$. |
| Total rainbow path | The colours of all path arcs and all internal vertices are pairwise distinct. |
| Shortest path in the strong condition | Path length is compared with the lengths of all simple directed paths between the same endpoints. |
| Both minimum palette sizes | Each feasible palette-size set has six as a least element. Its natural infimum is six. |
| Even value in the specified interval | The conclusion retains `4 ≤ k`, `k ≤ 2 * n - 4` and `Even k`, with `n = 8` and `k = 6`. |

For any path of positive length $l$, the rainbow test compares $2l-1$
colours. A palette of size at most five forces $l\le3$. For six ordered
pairs the only path within this length bound has three arcs. The colour
constraints on those paths force two pairs of colours to coincide,
while one of the paths forces a colour in the first pair to differ from
both colours in the second pair.

## Falsifier

A total colouring of the specified tournament with at most five colours
and a total rainbow path for every ordered pair would refute the lower
bound. A shorter path, repeated colour on a selected path, or missing arc
would refute the proposed upper-bound certificate for its ordered pair.

## Evidence

The theorem is `TotalRainbowConnectionSix.result`. Its proof uses finite
checks of the orientation and paths of at most three arcs, together with
a colour-pair contradiction for arbitrary total colourings. The preprint
locator is recorded in `Library/ConceptDynamics/lei2018totalrainbow.md`.

## Triage

### What the settlement shows

The proposed endpoint answers both parts of Problem 20 with one
eight-vertex tournament. Six colours suffice for geodesics and fewer
than six fail even when any directed path may be chosen. Other even
values and other orders are outside this construction.

## ASSUMED-UNVERIFIED

The literature screen is bounded. Its scope and the target statement are
recorded in [#42040](https://github.com/the-omega-institute/trureturing/issues/42040).

Lean verification of the canonical module and the four-slot escape audit
for `TotalRainbowConnectionSix.result` are pending. The two numerical
observations are same-module natural infima over existential colourings,
under the existential tournament relation. The audit requires an eligible
readout, reconstruction of the entire existential law, and verified
variation, sensitivity, observational dependence and binding evidence.
