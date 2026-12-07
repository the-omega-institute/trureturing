---
slug: two-liminal-burning-small-hypercubes
bibkey: bonato2025liminalburning
doi: 10.1016/j.disc.2026.115198
url: https://arxiv.org/pdf/2505.10727v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burning_time_eq
---

# Two-liminal burning of the small hypercubes

## Problem

Determine the optimal number of rounds for two-liminal burning on $Q_n$
in dimensions $2 \le n \le 6$ under persistent ignition eligibility.
In this convention an unburned vertex remains eligible for ignition
after its reveal. The result is $n$ throughout the interval. Theorem 5
covers $n \ge 7$ in the paper, and §6 asks for tighter bounds in general.
[Issue #37298](https://github.com/the-omega-institute/trureturing/issues/37298) · [arXiv:2505.10727v1](https://arxiv.org/pdf/2505.10727v1) · [Library note](../Library/Hamming/bonato2025liminalburning.md)

### Statement echo

| Game clause | Lean interpretation |
| --- | --- |
| All subsets of the $n$ coordinates are vertices, with edges between sets differing in one coordinate | `Vertex n` is `Finset (Fin n)`. `Adjacent` uses cardinality one of symmetric difference. |
| Initially every vertex is unburned and unrevealed | `initial n` has two empty sets. |
| The fire spreads one edge before the two moves | `spread` takes the union with all one-coordinate flips of previously burned vertices. Occupancy persists. A newly ignited vertex first spreads in the following round. |
| The Saboteur reveals two fresh vertices, or all that remain | `fresh` excludes both the propagated burned set and all previous reveals. `LegalMenu` requires a subset of cardinality `min 2 fresh.card`. An empty reveal is legal when fresh is empty. |
| The Arsonist ignites one revealed and unburned vertex | `eligible` allows every unburned vertex in the accumulated reveals, including the new reveal. When the board is unfinished every legal menu makes this set nonempty. |
| The Arsonist minimizes the finish time and the Saboteur maximizes it | `Wins` quantifies over every legal menu and then an eligible reply, recursively from the resulting state. A completed spread ends the round. `burningTime` takes the least winning horizon from the initial state. |
| Exact value in every dimension from two to six | `burning_time_eq` quantifies `n : ℕ` under `2 ≤ n` and `n ≤ 6` and concludes `burningTime 2 n = n`. |

## Motivation

The small cubes test where the $n-1$ formula from Theorem 5 can begin.
The first-source antipode gives a uniform deadline, while the lower
bound depends on adaptive menus in the small dimensions.

## Gap

The arXiv rule paragraph points to the current reveal when describing
ignition, while the proofs of Theorems 10 and 11 use earlier reveals.
These readings differ. In $Q_2$, the Saboteur can reveal an antipodal
pair first. Whichever member is ignited, the other remains unburned
after the second spread and the fresh set is empty. Persistent
eligibility allows ignition in round two. If ignition is restricted to
the current reveal, the Arsonist must pass, and propagation finishes in
round three. The result here is scoped to persistent eligibility.

## Route

At the start of round $n$, a fire that was ignited in round one can
spread to radius $n-1$. Therefore only its antipode can still need
ignition. If it does, the current reveal must include it when it has
not already been revealed.

For $n=2$ the first pair already leaves a survivor at the one-round
deadline. For the remaining dimensions, translate the first ignition
to the empty set. When needed, the intermediate pairs in normalized
coordinates are
$\{\{1,2\},\{1,3\}\}$,
$\{\{1,3,4\},\{1,3,5\}\}$, and
$\{\{1,4,5,6\},\{1,3,5,6\}\}$. Swap coordinates to normalize the
second and third replies when needed. In round $n-1$, offer $[n]$
and $[n]\setminus\{1\}$ in the current coordinates. At each branch
the certificate checks the fresh pair, checks that earlier reveals
have burned, and follows either ignition. Every leaf identifies a
survivor. This covers every Arsonist history compatible with the
Saboteur strategy. The upper bound covers arbitrary legal Saboteur
histories.

## Falsifier

An Arsonist strategy that forces completion by round $n-1$, or a
Saboteur strategy that prevents completion by round $n$, would disprove
the claim under persistent eligibility in an admissible dimension.

## Evidence

The theorem `burning_time_eq` combines the propagation argument with
the verified strategy tree and monotonicity in the horizon.
[Lean source](../D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.lean)

## Triage

The theorem gives the exact value under persistent eligibility in each
of dimensions two through six.

## ASSUMED-UNVERIFIED

The final journal wording and literature priority remain unverified.
The result covers the small-dimensional specialization with persistent
eligibility. Section 6’s broader question also includes other values
of $k$. [arXiv:2505.10727v1, §6](https://arxiv.org/pdf/2505.10727v1)
