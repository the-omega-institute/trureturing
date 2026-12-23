---
slug: fixed-capacity-liminal-burning-large-hypercubes
bibkey: bonato2025liminalburning
doi: 10.1016/j.disc.2026.115198
url: https://arxiv.org/pdf/2505.10727v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.fixed_k_burning_time_eq
---

# Fixed-capacity liminal burning of large hypercubes

## Problem

Find a sufficient dimension threshold for exact persistent liminal
burning time at fixed capacity k ≥ 2.
[Issue #37329](https://github.com/the-omega-institute/trureturing/issues/37329)

## Motivation

A dimension threshold determines when the upper bound n − 1 is sharp
as the menu capacity varies.

## Gap

The proof of the lower bound needs enough fresh choices at each of many
consecutive ranks. A single representative per rank cannot supply the
required menu at capacity k.

## Route

The Arsonist upper strategy works for n ≥ 7. The Saboteur strategy uses k
mutually incomparable vertices at each rank from 3 through n − 3,
on the n − 1 coordinates outside a marker chosen from the opening.
Those rank families supply the later menus after normalizing the first
ignition. The lower strategy follows all eligible replies.

## Falsifier

Either a winning horizon at or below n − 2 or a Saboteur strategy that
defeats the n − 1 deadline within the stated range would contradict the result.

## Evidence

For k ≥ 2 and n ≥ 4k + 5, `fixed_k_burning_time_eq` gives the least
winning horizon n − 1.
[Lean source](../D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.lean)

## Triage

Exact theorem for the stated threshold and persistent eligibility.

## ASSUMED-UNVERIFIED

The optimal dimension threshold and the wording of the final journal
rules remain unverified here.
[Library note](../Library/Hamming/bonato2025liminalburning.md)
