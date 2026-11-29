---
slug: idnani-2026-cycle-patrol-speed
bibkey: idnani2026cyclepatrol
doi: 10.48550/arXiv.2610.15115
url: https://arxiv.org/html/2610.15115v1#S6.I1.i5
triage: theorem
motivation_gids:
  - D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/MarkovPrefixMass.markov_chain_law_map_prefix_apply_singleton
---

# The optimal expected cover time of a cycle

## Problem

> Finding the schedule that minimises expected cover time, or that minimises
> maxₖ P(L = k) so as to make coverage as uniform as possible, is a
> non-trivial optimisation over the space of step-probability sequences.

The speed objective asks for the minimum of the expected first-cover
time on each cycle Cₙ, n ≥ 3. The walk starts at 0 and takes
independent clockwise or counterclockwise steps. At time t it moves
clockwise with the prescribed probability p(t). Each admissible
schedule admits a constant c > 0 with c ≤ p(t) ≤ 1 − c for every t.
[Versioned question](https://arxiv.org/html/2610.15115v1#S6.I1.i5) ·
[Original model](https://arxiv.org/html/2610.15115v1#S2.SS1)

## Motivation

The paper analyzes the distribution of the last vertex found.
Its separate expected-time objective depends on when the last
discovery occurs. Finite prefix masses of a stochastic walk arise
from products of its step or transition weights.

## Gap

After n − 1 steps, coverage requires n distinct positions including
the start. The uniform margin for each admissible schedule gives
positive probability to an immediate reversal, which repeats the
initial vertex and prevents such early coverage. Admissible constant
schedules can still approach the all-clockwise walk arbitrarily closely.

## Route

Put m = n − 1. A block of m all-clockwise steps visits every vertex
regardless of its starting point. For disjoint blocks the probability
that the first k all fail is bounded by (1 − cᵐ)ᵏ. Summing this
geometric bound gives E[T] ≤ m/cᵐ. Constant p in (0,1) gives E[T] ≤
m/pᵐ. These schedules approach m as p tends to 1.

## Falsifier

An admissible schedule with E[T] ≤ m would contradict strict
nonattainment. A positive gap common to all admissible schedules would
contradict the family of constant schedules whose geometric upper
bounds tend to m. A single admissible schedule with infinite mean
would contradict the first conclusion.

## Evidence

The first-cover time is defined from the visited residues in
ℤ/nℤ, including the start and recording infinity on paths with no cover.
Its expectation uses the countable product of the Bernoulli step laws.
The Lean theorem proves finite expectation, the strict lower bound and the greatest lower bound at the stated cycle sizes.
[Lean result](../D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.lean) ·
[Original definition](https://arxiv.org/html/2610.15115v1#S2.SS2) ·
[Problem #35490](https://github.com/the-omega-institute/trureturing/issues/35490)

## Triage

The geometric block estimate gives a finite upper bound for each
admissible schedule. A first-pair reversal has positive probability,
so every admissible expectation exceeds n − 1. The constant schedules
give the sharp infimum n − 1.
Prescribing a single margin c for the whole class would give a
different feasible set. Last-coverage-vertex fairness is a separate
objective.

## ASSUMED-UNVERIFIED

The bounded screen found no earlier solution of the specified
expected-time problem. General literature coverage and worldwide
priority remain unverified.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35490)
