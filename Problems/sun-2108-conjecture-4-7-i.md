---
slug: sun-2108-conjecture-4-7-i
bibkey: sun2022arithmeticpermanents
doi: 10.48550/arXiv.2108.07723
url: https://arxiv.org/abs/2108.07723v7
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.factorialSquare
---

# Sun Conjecture 4.7(i) on tangent permanents

## Problem

For every odd composite integer $n>1$, put $m=(n-1)/2$ and
\[
t_n=\frac1{\sqrt n}\operatorname{per}
\left[\tan\left(\frac{\pi jk}{n}\right)\right]_{1\le j,k\le m}.
\]
Conjecture 4.7(i) asks whether $t_n\equiv0\pmod n$. The formal
statement gives an integer $T$ whose real cast equals $t_n$ and such
that $n\mid T$. [Source, p. 27 and equation (1.22)](../Library/Fourier/sun2022arithmeticpermanents.md#trigonometric-permanent-clauses)

## Motivation

The normalized tangent permanent is integral at odd orders. The
composite-order divisibility includes matrices with column indices
sharing a factor with $n$.

## Gap

The source gives integrality in Theorem 1.7(i) and poses the
composite-order congruence as a conjecture. The bounded literature
screen identified no proof of this clause. [Preregistration #35625](https://github.com/the-omega-institute/trureturing/issues/35625)

## Route

Integral cyclic-polynomial tangent columns of augmentation $k$
evaluate to the tangent entries after first-column row scaling.
The row factors give the positive normalization in (1.22).
Character orthogonality and the signed-cycle permanent expansion give
the congruence $T\equiv(m!)^2\pmod n$ for odd $n>1$. At composite order
$n=ab$, the factors $a,b\ge3$ are at most $m$, so $ab$ divides $(m!)^2$.

## Falsifier

An odd composite $n>1$ for which $t_n$ has no integer representative
divisible by $n$ would refute the claim.

## Evidence

`D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.factorialSquare`
gives the integer witness and its factorial-square congruence. The
proof of `result` uses $n\mid(m!)^2$ at odd composite order and
records the exact tangent divisibility as its second conjunct.
The index $i:\operatorname{Fin}m$ denotes $i.\mathrm{val}+1$.
Permutation inversion identifies the row-indexed source permanent with
the column-indexed formal permanent. [Blueprint](../Blueprint/D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.md)

## Triage

Theorem. The conclusion is uniform over the stated composite orders.

## ASSUMED-UNVERIFIED

Literature completeness and worldwide priority remain unverified.
