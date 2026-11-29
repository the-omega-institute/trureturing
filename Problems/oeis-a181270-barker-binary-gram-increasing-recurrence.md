---
slug: oeis-a181270-barker-binary-gram-increasing-recurrence
bibkey: hardin2010a181270
doi: null
url: https://oeis.org/A181270
triage: theorem
motivation_gids:
  - D5/S1/Words/Patterns/BarkerBinaryGramRecurrenceRefutation.result
---

# Barker's A181270 increasing binary Gram-row recurrence

## Problem

R. H. Hardin's OEIS A181270 entry (Oct 10 2010) counts binary $2\times n$
matrices whose input rows and whose Gram rows over $\mathbf F_2$ are both
strictly increasing in lexicographic order. Colin Barker's conjecture in
the FORMULA block (Mar 27 2018) states

> a(n) = 4*a(n-1) + 4*a(n-2) - 16*a(n-3) for n>4.

The sequence starts at width one. [OEIS locator](../Library/RecurrenceAlgebraic/hardin2010a181270.md)
[Preregistration #36132](https://github.com/the-omega-institute/trureturing/issues/36132)

## Motivation

The frozen A181278 refutation concerns strictly decreasing Gram rows and
uses the opposite Gram comparison. Its recurrence assertion includes width
four. For the increasing Gram comparison, Barker's stated range begins at
width five.

## Gap

The OEIS FORMULA presents Barker's recurrence as a conjecture and credits
Václav Kotěšovec (Nov 27 2012) with the empirical closed form
$3\cdot4^{n-2}-(3+(-1)^n)\cdot2^{n-4}$ for $n\ge2$. The bounded prior-work
search documented in the preregistration found no earlier proof of the
increasing-row recurrence. Global priority is unverified.

## Route

Represent a matrix by its ordered columns in `Fin n → Bool × Bool`.
Project the two input rows and their two Gram rows to lists in index order.
The count filters matrices using `List.Lex (· < ·)` on both row pairs, with
`false` representing zero. The Gram dot products fold XOR over the
entrywise conjunctions.

The increasing Gram condition accepts the three triples $001,010,011$ in
$(p,q,r)$ order. Expand its indicator in the eight binary characters.
Splitting at the first unequal column gives a geometric convolution for
each character. Their sum yields
$16a(n)=3\cdot4^n-3\cdot2^n-(-2)^n$ for $n\ge2$, which is Kotěšovec's
formula multiplied by 16. The three bases are roots of the characteristic
polynomial $(t-4)(t-2)(t+2)$.

## Falsifier

A literal count violating the identity at any width $n\ge5$ would
refute the recurrence. At width four its left side, in the subtraction-free
equation, exceeds its right side by eight.

## Evidence

In `D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.lean`,
`a181270` is the literal count, `result` proves the recurrence for every
natural $n\ge5$, and `width_four_residual` gives the sharp boundary.
Moving the negative term to the left preserves the integer equation and
lets Lean state it in natural arithmetic.

## Triage

`theorem`. The recurrence and the width-four residual follow from the
same character sums.

## ASSUMED-UNVERIFIED

The preregistration records a bounded literature search by title, sequence
identifier, and formula. Exhaustive coverage and publication priority remain
unverified. Extensions to matrices with more than two rows or to Gram
products over fields other than $\mathbf F_2$ are outside the verified scope.
