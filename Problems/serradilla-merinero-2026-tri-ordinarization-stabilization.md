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

This is the second clause of Question 8.1. Here g is the number of gaps of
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

An admissible j and two genera at least 6j + 20 with unequal counts would
contradict the proposed stabilization bound.

## Evidence

Remark 6.5 reports an exhaustive enumeration through genus 32 and
fixed-depth monotonicity within that computed range.
[Beyond quasi-ordinarization, Remark 6.5](https://arxiv.org/pdf/2612.26281v1#page=16)

The Lean theorem `D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability.t3Count_stabilizes`
proves that, for every natural number j and every g ≥ 6j + 20, the count at
depth ⌊g/2⌋ − 2 − j equals the count at the corresponding depth for genus
6j + 20. The shift is a bijection on the two native semigroup families at
adjacent genera. It preserves the multiplicity and translates the three
largest gaps together, so the even differences used in the closure test
are unchanged. Induction gives the asserted equality at all larger genera.

## Triage

The theorem target is an explicit uniform bound for the second clause. The proof establishes the same stabilization from genus 6j + 18, where the depth is 2j + 7. The named theorem states stabilization from 6j + 20. The terminal and support Reg audits remain incomplete. [Reg #45133](https://github.com/the-omega-institute/trureturing/issues/45133) · [Reg #45140](https://github.com/the-omega-institute/trureturing/issues/45140)
The fixed-depth monotonicity clause is a separate question.

## ASSUMED-UNVERIFIED

The four-slot Reg audit remains incomplete. At fixed j both count
readouts are constant across eligible genera. Successor interventions
supply negative law witnesses, while actual observational dependence
still needs evidence. [Reg #45133](https://github.com/the-omega-institute/trureturing/issues/45133)

Question 8.1 also asks about monotonicity at fixed depth for all genera.
The finite check in Remark 6.5 leaves that general assertion unresolved
here. [Question 8.1](https://arxiv.org/pdf/2612.26281v1#page=18)
