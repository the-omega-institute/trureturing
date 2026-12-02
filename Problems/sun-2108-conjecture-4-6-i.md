---
slug: sun-2108-conjecture-4-6-i
bibkey: sun2022arithmeticpermanents
doi: 10.48550/arXiv.2108.07723
url: https://arxiv.org/abs/2108.07723v7
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.factorialSquare
---

# Sun Conjecture 4.6(i) on sine permanents

## Problem

For every odd composite integer $n>1$, put $m=(n-1)/2$ and
\[
s_n=\frac{2^m}{\sqrt n}\operatorname{per}
\left[\sin\left(\frac{2\pi jk}{n}\right)\right]_{1\le j,k\le m}.
\]
Conjecture 4.6(i) asks whether $s_n\equiv0\pmod n$. The formal
statement gives an integer $S$ whose real cast equals $s_n$ and such
that $n\mid S$. [Source, p. 27 and equation (1.19)](../Library/Fourier/sun2022arithmeticpermanents.md#trigonometric-permanent-clauses)

## Motivation

The normalized sine permanent is integral at odd orders. The
conjecture asks for the additional divisibility at every odd
composite order, including odd prime powers.

## Gap

The source gives integrality in Theorem 1.6(i) and poses the
composite-order congruence as a conjecture. The bounded literature
screen identified no proof of this clause. [Preregistration #35625](https://github.com/the-omega-institute/trureturing/issues/35625)

## Route

Use the inversion-invariant Laurent polynomial sine columns of
augmentation $k$ and scale each row by its first-column sine value.
The row factors give the positive normalization in (1.19).
Character orthogonality and the signed-cycle permanent expansion give
the congruence $S\equiv(m!)^2\pmod n$ for odd $n>1$. At composite order
$n=ab$, the factors $a,b\ge3$ are at most $m$, so $ab$ divides $(m!)^2$.

## Falsifier

An odd composite $n>1$ for which $s_n$ has no integer representative
divisible by $n$ would refute the claim.

## Evidence

The first conjunct of the compiled theorem
`D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.result`
gives the required integer witness and divisibility. The index
$i:\operatorname{Fin}m$ denotes $i.\mathrm{val}+1$. Permutation
inversion identifies the row-indexed source permanent with the
column-indexed formal permanent. [Blueprint](../Blueprint/D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents.md)

## Triage

Theorem. The conclusion is uniform over the stated composite orders.

## ASSUMED-UNVERIFIED

Literature completeness and worldwide priority remain unverified.
