---
slug: barat-boyadzhiyska-freschi-2026-circulant-rainbow
bibkey: baratboyadzhiyskafreschi2026rainbow
doi: 10.48550/arXiv.2609.11437
url: https://arxiv.org/abs/2609.11437v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Products/CayleyIndependence.cayley_adj_iff
---

# The circulant alternative of Question 6.7

## Problem

János Barát, Simona Boyadzhiyska and Andrea Freschi, *Rainbow connecting
2-colorings of super-Dirac graphs*, arXiv:2609.11437v1, Question 6.7,
page 12, ask:

> Does every circulant (or Cayley) graph G of minimum degree v(G)/2 + C for
> some constant C have a generator-based rc2-coloring?

This dossier isolates the circulant clause on the fixed presentation of
\(\mathbb Z/n\mathbb Z\), for every positive \(n\), with an arbitrary
inverse-closed set of nonzero generators. One real constant \(C\) must work
when the minimum degree is at least \(n/2+C\).
[Question 6.7](https://arxiv.org/pdf/2609.11437v1#page=12) ·
[Library note](../Library/GraphMetrics/baratboyadzhiyskafreschi2026rainbow.md)

## Motivation

The paper's cyclic example at degree half the order has antipodes with no
generator-based rainbow path. The positive theorem tests whether a fixed
degree surplus removes this cyclic obstruction while retaining the paper's
generator-based condition. [Circulant issue](https://github.com/the-omega-institute/trureturing/issues/46350)

## Gap

The source asks for one absolute constant uniformly over all positive cyclic
orders and all inverse-closed zero-free generator sets. A coloring that uses
different colors along translates of one generator does not satisfy the
generator-based condition.

## Route

For a shift \(t\), let \(R(t)\) count ordered two-generator
representations of \(t\). At degree at least \(n/2+C\), every shift has
\(R(t)\ge 2C\). A greedy packing supplies disjoint pairs of inverse classes
for each missing shift.

If at most \(25r\) missing shifts have at most \(r\) representations for
every \(r\), independent inverse-class colors make the total failure mass
less than one for a sufficiently large \(C\). Otherwise a largest violating
cutoff yields a symmetric periodic half-set with full period subgroup size
\(m>50C\). Its baseline coloring and independent flips have exceptional
mass at most \(16/m\), while the other shifts contribute at most
\(921600m\exp(-\sqrt m/2400)\). One absolute threshold makes the sum less
than one, and the shift-coloring equivalence gives the required coloring.

## Falsifier

A family supplying, for every proposed real constant, a positive-order
cyclic presentation satisfying the zero-free, inverse-closed and degree
hypotheses without a generator-based rainbow two-coloring would refute the
existence theorem. A failure of the representation packing, periodic
half-set construction or exponential tail bound would invalidate the route.

## Evidence

The endpoint is
`D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.result`.
It quantifies over `[NeZero n]` and arbitrary `S : Set (ZMod n)`, with
hypotheses `0 ∉ S`, `∀ x ∈ S, -x ∈ S` and
`(n : ℝ) / 2 + C ≤ (S.ncard : ℝ)`. The order is \(n\) by `ZMod.card`
and every neighbor set has cardinality \(|S|\) by
`CayleyGridDegree.cayley_regular` and `SimpleGraph.ncard_neighborSet`.
The conclusion is the original `GeneratorBasedRC2 S` predicate, requiring
a symmetric two-edge-coloring constant on generator translates and a
two-edge path of different colors for each distinct nonadjacent pair.
No separate connectedness hypothesis is needed.
[Lean module](../D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.lean) ·
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.md)

## Triage

Tier 1 published question (2026). The circulant alternative has a `Proved`
resolution for every positive order. The least sufficient constant remains
open. The finite obstruction recorded in issue #46350 excludes \(C\le1\).
[Circulant issue](https://github.com/the-omega-institute/trureturing/issues/46350)

The general Cayley alternative has its own `Refuted` resolution.
[General Cayley dossier](barat-boyadzhiyska-freschi-2026-cayley-rainbow.md)

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded search remains unverified.
