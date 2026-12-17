---
slug: serradilla-merinero-2026-tri-ordinarization-stabilization
bibkey: serradillamerinero2026beyondquasiordinarization
doi: 10.48550/arXiv.2612.26281
url: https://arxiv.org/abs/2612.26281v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.card_truncated_fringe
---

# Stabilization of the tri-ordinarization counts at fixed deficit

## Problem

> Do the numbers t_{g,⌊g/2⌋−2−j} stabilize for fixed j, as the corresponding
> ordinarization numbers do [4, Theorem 13]?

This is the second clause of Question 8.1. It asks for eventual stabilization
for each fixed j. Here g is the number of gaps of
a numerical semigroup, m is its least positive element, and the depth
is the count of its positive elements at most g − 2. Section 6 counts
the semigroup at that depth when m ≤ g − 2 and swapping m for the third-largest
gap yields a numerical semigroup. [Paper v1, p. 18](https://arxiv.org/pdf/2612.26281v1#page=18) · [Preregistration #45110](https://github.com/the-omega-institute/trureturing/issues/45110)

## Motivation

Stabilization asks whether the high-depth counts eventually stop depending on
the genus when the distance from the maximal depth stays fixed.
The frozen Buchweitz result `card_truncated_fringe` gives an exact finite
cardinality for a truncated sumset under its spacing and cap bounds. It is
a precedent for counting by structural decomposition in numerical semigroup
problems.

## Gap

The prior answer is partial. Serradilla-Merinero's Theorem 6.4 proves that
for every genus g ≥ 12 exactly one semigroup attains depth ⌊g/2⌋ − 2,
so the fixed-deficit count for j = 0 is already constant on that range.
The remaining stabilization question concerns positive deficits.
[Beyond quasi-ordinarization, Theorem 6.4](https://arxiv.org/pdf/2612.26281v1#page=15)

Bras-Amorós's Theorem 13 parametrizes the high-ordinarization families
when (g + 2)/3 ≤ r ≤ ⌊g/2⌋. Its depth statistic counts positive members
through g and its parametrization has no third-gap swap condition.
[The ordinarization transform, Theorem 13](https://arxiv.org/pdf/1203.5000v1#page=9)

## Route

Use the high-depth parity and even tail to shift each odd member up by two
while fixing the even members. Compare the genus, depth and swap validity
at both endpoints.

## Falsifier

A natural number j and two genera at least 6j + 18 with unequal counts at
their respective depths ⌊g/2⌋ − 2 − j would contradict the bound.

## Evidence

Remark 6.5 reports an exhaustive enumeration through genus 32 and
fixed-depth monotonicity within that computed range.
[Beyond quasi-ordinarization, Remark 6.5](https://arxiv.org/pdf/2612.26281v1#page=16)

The Lean theorem `D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability.t3Count_stabilizes`
proves that, for every natural number j and every g ≥ 6j + 18, the count at
depth ⌊g/2⌋ − 2 − j equals the count at genus 6j + 18 and depth 2j + 7.
The shift is a bijection on the two native semigroup families at adjacent
genera. It preserves the multiplicity and translates the three largest
gaps together, so the even differences used in the closure test are
unchanged. Induction gives the asserted equality at all larger genera.

## Triage

The theorem supplies the uniform sufficient bound g ≥ 6j + 18 for the
eventual stabilization clause. The fixed-depth monotonicity clause is a
separate question.

## ASSUMED-UNVERIFIED

The optimal stabilization threshold is unverified here.

The terminal theorem’s four-slot Reg audit remains incomplete. At fixed j,
both actual count readouts are constant across genera g ≥ 6j + 18.
Successor interventions give negative law witnesses. Binding the guarded
genus subtype was rejected against the original natural-number binder in
the prior attempt. [Terminal audit #45133](https://github.com/the-omega-institute/trureturing/issues/45133)

The support declarations `Internal.mem_nongapsUpTo` and
`Internal.parity_of_high_ordinarization` still lack current validated
owner-mirror binding evidence. [Support audit #45140](https://github.com/the-omega-institute/trureturing/issues/45140)

Question 8.1 also asks about monotonicity at fixed depth for all genera.
The finite check in Remark 6.5 leaves that general assertion unresolved
here. [Question 8.1](https://arxiv.org/pdf/2612.26281v1#page=18)
