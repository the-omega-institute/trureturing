---
slug: marikov-2026-periodic-snake-two-copies
bibkey: marikov2026polyominoinclusion
doi: 10.48550/arXiv.2612.24925
url: https://arxiv.org/abs/2612.24925v1
triage: theorem
motivation_gids:
  - D5/S3/StatisticalMechanics/HardCore/SquareGridCoordinates
---

# Two copies certify a periodic snake word

## Problem

Andrey Marikov, *The polyomino inclusion problem is undecidable*,
arXiv:2612.24925v1, §8(4), asks “Prove that if QQ is a snake word then so is Qω.”
Take any nonempty finite word Q of east, north, west and south unit moves
on the integer square lattice. Its trace starts at the origin and includes
the vertex reached after the last move. A snake has distinct vertices,
uses side-sharing consecutive cells and forbids side-sharing at
nonconsecutive indices. Corner contacts are allowed.
[§2.1](https://arxiv.org/pdf/2612.24925v1#page=2) ·
[§8(4)](https://arxiv.org/pdf/2612.24925v1#page=9) ·
[Preregistration #45862](https://github.com/the-omega-institute/trureturing/issues/45862)

## Motivation

The frozen square-grid model uses the same four nearest-neighbor edges.
[Square-grid coordinates](../Blueprint/D5/S3/StatisticalMechanics/HardCore/SquareGridCoordinates.md)

The criterion gives a uniform finite test for the infinite periodic
trace. It reduces every pair of indices of that trace to two copies or
to the planar separation argument. A single copy is insufficient.
The word ENNW is a snake, and its second copy immediately revisits the
penultimate vertex. For a one-letter period the trace is a straight
ray. The empty word has a singleton finite trace and no infinite
periodic move word.

## Gap

David’s 1997 item 1(a) already asserts the equivalent finite-powers
criterion without proof. Marikov’s earlier Zenodo report leaves it
as Conjecture 4.1′. Marikov v1 reports exhaustive checks through length 20.
Chen et al. give the needed planar translation theorem. The bounded
source check did not identify a proof of the full square-grid
side-contact criterion before the preregistration. [Literature note](../Library/GraphMetrics/marikov2026polyominoinclusion.md)

## Route

Let n be the length of Q, let p be the infinite trace, and put d = p(n)
and V = {p(0), …, p(n−1)}. The next block contains p(n), and the
two-copy hypothesis includes p(2n). It gives d nonzero and disjointness
of V and V+d. The lattice translate lemma gives disjointness for
every positive shift. Its full proof uses a least colliding shift,
a path crossing a strip spanned by an intermediate translate, and
cancellation of discrete angle increments around the rectangle of
pairwise vertex differences.

For a side contact from x in V to y+kd with y in V and k ≥ 2, append the
contact edge to a walk in V from y to x. The translate lemma applied
to the extended walk yields either a pair in V at displacement d or
a point y+(k±1)d in V. The two witnesses cannot both be the new point
because d is nonzero. This excludes all distant side contacts.
The two-copy hypothesis handles pairs at period separation zero or
one. The reverse implication restricts the infinite trace to the
first 2n moves.

## Falsifier

A nonempty four-direction word whose two-copy trace obeys the
convention above but whose infinite trace repeats a vertex or contains
a nonconsecutive side contact would refute the implication. The
nearest-neighbor convention is checked against Manhattan distance one.

## Evidence

`marikov_8_4` proves the implication on the full domain.
`marikov_8_4_iff` gives the criterion in both directions.
The Lean module contains the lattice separation and contact arguments.
[Lean source](../D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake.md)

## Triage

Tier 1, exact numbered published question. The converse follows by
taking a prefix. The frozen resolution marker requires the canonical
publication stage.

## ASSUMED-UNVERIFIED

Priority beyond the bounded literature search remains unverified.
