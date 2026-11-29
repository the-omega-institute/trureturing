---
slug: oeis-a323111-half-total-composition-range
bibkey: heinz2019a323111
doi: null
url: https://raw.githubusercontent.com/oeis/oeisdata/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A323/A323111.seq
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Compositions/HeinzA323111.result
---

# The half-total composition range in OEIS A323111

## Problem

Václav Kotěšovec’s formula line in revision 14 reads
“Conjecture: a(n) ~ n * 2^(n-3).” The entry counts ordered compositions
of $2n$ whose largest and smallest parts differ by $n$, for $n\ge1$.
The Lean count is the finite cardinality of Mathlib compositions with these
two attained extrema. At zero the empty list has no extrema, so the count is
zero. The exact conclusion is convergence of the real ratio
$8a(n)/(n2^n)$ to $1$ along the natural numbers.
[Library note](../Library/Asymptotics/heinz2019a323111.md)

## Motivation

The range diagonal is closely related to the minimum-part statistics of
compositions with half the total. A position mark identifies which of several
equal minima to increase by $n$.

## Gap

The bounded literature screen found no exact settlement among the sources
listed in the Library note. It records the parallel asymptotics, the numerical
sequence difference, and the unordered-partition antecedent. Historical
priority is unverified. This is a Tier 1 named conjecture.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/35940)

## Route

Lower the unique largest part by $n$ and mark where it occurred. Another
part attains the resulting minimum. Increasing the marked minimum by $n$
recovers the original composition in order.

Splitting at a marked $1$ yields the exact count $(n+2)2^n/8$ for $n\ge2$.
The correction adds marks at repeated minima greater than $1$ and removes
marks at a unique $1$. Either family injects into compositions with all parts at
least $2$, together with a position or insertion slot. Splitting those compositions
at their first part gives the Fibonacci recurrence and the bound $(7/4)^n$.
The resulting real error bound $2/n+8(7/8)^n$ tends to zero.

## Falsifier

A difference of extrema with the wrong total, a lost position in either
bijection, an error term that fails to vanish, or a nonstandard axiom in the
settling declaration defeats the proposed formal settlement.

## Evidence

The single settling declaration is
`D5.S3.Combinatorics.Compositions.HeinzA323111.result`. The typed Blueprint
links the exact claim to this dossier.

## Triage

The proof uses the marked-minimum construction and finite estimates. The
related asymptotic formulas explain the same leading term.

## ASSUMED-UNVERIFIED

The literature check covers the fixed OEIS entries, the related
minimum-part results, the reported numerical difference and the
unordered-partition analogue. Historical priority beyond those
sources remains unverified.
