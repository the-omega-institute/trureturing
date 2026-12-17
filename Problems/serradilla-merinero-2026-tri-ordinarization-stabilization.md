---
slug: serradilla-merinero-2026-tri-ordinarization-stabilization
bibkey: serradillamerinero2026beyondquasiordinarization
doi: 10.48550/arXiv.2612.26281
url: https://arxiv.org/abs/2612.26281v1
triage: theorem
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

## Gap

The corresponding high-ordinarization theorem concerns a different depth
statistic and does not impose validity of the third-gap swap.

## Route

Use the high-depth parity and even tail to shift each odd member up by two
while fixing the even members. Compare the genus, depth and swap validity
at both endpoints.

## Falsifier

An admissible j and two genera at least 6j + 20 with unequal counts would
contradict the proposed stabilization bound.

## Triage

The theorem target is an explicit uniform bound for the second clause.
The fixed-depth monotonicity clause is a separate question.
