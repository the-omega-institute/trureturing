---
slug: mao-2026-foatic-table4-row4
bibkey: mao2026foatic
doi: null
url: https://arxiv.org/html/2610.40882v1#S7.T4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.canonical_starts_first_iff_fixes_first
  - D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.canonical_ends_max_iff_fixes_max
---

# Mao's Foatic telescoping conjecture for rotation–reversal

## Problem

For each positive integer \(N\) and \(p\in S_N\), write \(A(p)=[p(1)=1]\) and \(B(p)=[p(N)=N]\). Let \(K(p)=[p(N)=1]\).
Let \(F\) flatten the cycles, with their maxima first and in increasing order by maximum. Write \(C\) for complement, \(R\) for position reversal, \(I\) for inversion, \(Q^2=C\circ R\), and \(D=Q^2\circ I\).
Row 4 of Table 4 conjectures that, for \(T=R\circ F^{-1}\circ Q^2\circ F\),
$$
A(p)-B(p)=f(p)-f(T(p)),\qquad f=A+K.
$$

## Motivation

The pointwise equation identifies the proposed telescoping function and implies that the difference of endpoint indicators has average zero on every orbit.
[Preregistration #41832](https://github.com/the-omega-institute/trureturing/issues/41832)

## Gap

The source reports exact checks at sizes 4 through 7 and conjectures the displayed function for arbitrary size.
[Table 4](https://arxiv.org/html/2610.40882v1#S7.T4)

## Route

Rotation of the Foata word preserves adjacent N, 1 and exchanges the fixed-endpoint conditions under inverse Foata. The pair detects K at sizes above one because the final canonical cycle starts at N. The outer reversal exchanges K with the first fixed-point indicator.

## Falsifier

Any positive-size permutation violating the signed identity for the specified action would refute this row.

## Evidence

The Lean theorem `table4_row4` in `MaoFoaticTableFour` proves the displayed identity for arbitrary permutations of `Fin (n + 1)`, with \(N=n+1\).

## Triage

The equation holds for every positive size, including size one, where both endpoint indicators are one and every action fixes the sole permutation. Summing the pointwise differences around an orbit gives zero.

## ASSUMED-UNVERIFIED

The full Sheridan–Rossi dissertation and literature priority beyond the consulted sources remain unverified.
