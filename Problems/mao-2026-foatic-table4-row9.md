---
slug: mao-2026-foatic-table4-row9
bibkey: mao2026foatic
doi: null
url: https://arxiv.org/html/2610.40882v1#S7.T4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.canonical_starts_first_iff_fixes_first
  - D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.canonical_ends_max_iff_fixes_max
---

# Mao's Foatic telescoping conjecture for reversal–rotation

## Problem

For each positive integer \(N\) and \(p\in S_N\), write \(A(p)=[p(1)=1]\) and \(B(p)=[p(N)=N]\). Let \(E(p)=[p\text{ has exactly one cycle}]\), counting singletons.
Let \(F\) flatten the cycles, with their maxima first and in increasing order by maximum. Write \(C\) for complement, \(R\) for position reversal, \(I\) for inversion, \(Q^2=C\circ R\), and \(D=Q^2\circ I\).
Row 9 of Table 4 conjectures that, for \(T=Q^2\circ F^{-1}\circ R\circ F\),
$$
A(p)-B(p)=f(p)-f(T(p)),\qquad f=A+E.
$$

## Motivation

The pointwise equation identifies the proposed telescoping function and implies that the difference of endpoint indicators has average zero on every orbit.
[Preregistration #41832](https://github.com/the-omega-institute/trureturing/issues/41832)

## Gap

The source reports exact checks at sizes 4 through 7 and conjectures the displayed function for arbitrary size.
[Table 4](https://arxiv.org/html/2610.40882v1#S7.T4)

## Route

Starting the canonical word with N detects one cycle, and ending it with N detects a fixed last label. Reversal exchanges the two word conditions. Outer rotation exchanges fixed endpoints and preserves the cycle count by conjugation.

## Falsifier

Any positive-size permutation violating the signed identity for the specified action would refute this row.

## Evidence

The Lean theorem `table4_row9` in `MaoFoaticTableFour` proves the displayed identity for arbitrary permutations of `Fin (n + 1)`, with \(N=n+1\).

## Triage

The equation holds for every positive size, including size one, where both endpoint indicators are one and every action fixes the sole permutation. Summing the pointwise differences around an orbit gives zero.

## ASSUMED-UNVERIFIED

The full Sheridan–Rossi dissertation and literature priority beyond the consulted sources remain unverified.
