---
slug: three-four-liminal-burning-small-hypercubes
bibkey: bonato2025liminalburning
doi: 10.1016/j.disc.2026.115198
url: https://arxiv.org/pdf/2505.10727v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.burning_numbers
---

# Three- and four-liminal burning of small hypercubes

## Problem

Determine the least winning horizons on the four-, five- and six-cubes
for each capacity in {3, 4} under persistent ignition eligibility.
[Issue #37314](https://github.com/the-omega-institute/trureturing/issues/37314)

## Motivation

These cubes show where a third fresh reveal can improve on the two-liminal
deadline. They also distinguish the effects of menu capacity from dimension.

## Gap

The v1 rule paragraph in §1 admits a current-menu reading. This problem
uses persistent eligibility, as in the proofs that allow earlier reveals.

## Route

The Saboteur verifies the early menus and accounts for old reveals that
remain eligible. A five-dimensional face supplies the early menus in
dimensions five and six. For the six-cube upper bound, the Arsonist uses
the survivors of the first three sources to choose a fourth source that
allows completion in round five.

## Falsifier

Either a winning earlier horizon or a Saboteur strategy that defeats the
stated deadline in one of the six cases would contradict the result.

## Evidence

For both capacities, `burning_numbers` gives 4, 5 and 5 in dimensions
4, 5 and 6, respectively.
[Lean source](../D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.lean)

## Triage

Exact theorem for the stated capacities, dimensions and eligibility rule.

## ASSUMED-UNVERIFIED

The final journal wording and the literature priority of these three
values remain unverified.
[Library note](../Library/Hamming/bonato2025liminalburning.md)
