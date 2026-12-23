---
slug: mathar-a025272-six-term-recurrence
bibkey: mathar2014a025272
doi: null
url: https://oeis.org/A025272/internal
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence.mathar_recurrence
---

# Mathar's six-term recurrence for OEIS A025272

## Problem

OEIS A025272 has offset one. Its sequence is given by
$a(1)=a(2)=a(3)=1$, $a(4)=2$ and
$a(n)=\sum_{i=1}^{n-1}a(i)a(n-i)$ for every $n\ge5$.
The FORMULA section of revision 19 attributes the following statement
to R. J. Mathar on November 21, 2014.

> Conjecture: n*a(n) +(n+1)*a(n-1) +10*(-2*n+5)*a(n-2) +2*(2*n-9)*a(n-3) +2*(12*n-67)*a(n-4) +20*(n-7)*a(n-5)=0.

The formula has no explicit onset. Every integer index $n\ge6$ has all
six source terms in range, and the equality is over the integers.
[OEIS A025272, revision 19](https://oeis.org/A025272/internal)

## Motivation

The six-term relation constrains the whole sequence defined by the
convolution. An exact formal generating-series identity accounts for
both the recurrence and its valid onset.

## Gap

The source still labels Mathar's line a conjecture and gives a
four-term recurrence credited to Václav Kotešovec. The shorter
recurrence algebraically implies the six-term equation on the shared
domain. The checked sources do not supply a proof connecting the
convolution to that shorter recurrence and using it to settle the
exact six-term assertion. [Issue #38610](https://github.com/the-omega-institute/trureturing/issues/38610)

## Route

Extend the sequence by $a(0)=0$ and let $A=\sum_{n\ge1}a(n)X^n$ over
$\mathbb Z[[X]]$. The convolution and the first four coefficients give
$A^2-A=-X+X^3+X^4$. Put $P=1-4X+4X^3+4X^4$. Differentiation and
$(2A-1)^2=P$ give

$$PXA'+(2X-6X^3-8X^4)A=X-3X^3-4X^4.$$

Extracting the coefficient at $n\ge5$ gives Kotešovec's recurrence
with left-hand residual
$L(n)=na(n)+(-4n+6)a(n-1)+(4n-18)a(n-3)+(4n-24)a(n-4)$.
For each $n\ge6$, Mathar's expression is $L(n)+5L(n-1)$.

## Falsifier

An index $n\ge6$ at which the original convolution sequence violates
the displayed integer equality would contradict the formal theorem.

## Evidence

`D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence.mathar_recurrence`
proves the recurrence on the original integer sequence for every
natural $n\ge6$. Its first possible lagged index is one.
The Blueprint carries the typed `Proved` claim for this theorem.
The compiled Reg mirror establishes the whole-law equivalence, variation,
sensitivity of every lag, and dependence of the observations on the index.
Source binding is unfinished. The inspector returned `declared_unresolved`
with `IE-C050 ClosedTruthReadout` for the `Nat.mod` source operand and no
binding certificate. [Preregistration #38610](https://github.com/the-omega-institute/trureturing/issues/38610) · [Reg precedent #30493](https://github.com/the-omega-institute/trureturing/issues/30493)
The OEIS quotation is attributed to R. J. Mathar and the OEIS
Foundation under CC BY-SA 4.0. [License](https://creativecommons.org/licenses/by-sa/4.0/)

## Triage

The proof explains the relation between the two published recurrences.
The four-term identity is an internal proof step and a previously
published formula. The settlement is for Mathar's exact six-term
conjecture. Minimal recurrence order, generalizations to other initial
values, and consequences for neighboring problems are unverified here.

## ASSUMED-UNVERIFIED

The literature screen is bounded. Worldwide priority and exhaustive
literature coverage remain unverified.
