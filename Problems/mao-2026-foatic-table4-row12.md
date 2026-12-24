---
slug: mao-2026-foatic-table4-row12
bibkey: mao2026foatic
doi: null
url: https://arxiv.org/abs/2610.40882v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataForward_foataInverse
---

# Mao's Foatic telescoping conjecture for rotation–inversion, row 12

## Problem

For every positive integer \(N\) and \(p\in S_N\), let \(F\) flatten
the canonical cycles, including singleton cycles, each written with its
maximum first and ordered by increasing maxima. Let \(I(p)=p^{-1}\),
\(J(i)=N+1-i\), \(Q^2(p)=J\circ p\circ J\), and
\(D=Q^2\circ I\). Write \(L(p)=\sum_{i=1}^{N}[\forall j<i,\ p(j)<p(i)]\) and \(M(p)=\sum_{i=1}^{N}[\forall j>i,\ p(i)<p(j)]\), where all positions are in \(\{1,\ldots,N\}\). The indicators and sums are integers.
Table 4 row 12 of Section 7 asserts that for \(T=I\circ F^{-1}\circ Q^2\circ F\),
$$
L(p)-M(p)=L(p)-L(T(p)).
$$
[Versioned Table 4](https://arxiv.org/html/2610.40882v1#S7.T4)

## Motivation

The proposed potential is the left-to-right maximum count and the constant is zero.
Summing the pointwise differences around a Foatic orbit cancels them.
[Preregistration #41837](https://github.com/the-omega-institute/trureturing/issues/41837)

## Gap

The caption reports exact checks at sizes 4 through 7. Section 7
conjectures the indicated pointwise potential at arbitrary size.
La Croix and Roby's earlier Foatic work concerns orbit averages.
[Earlier paper](https://arxiv.org/abs/2008.03292v1)

## Route

Mao Proposition 5.8 preserves right-to-left minima under the Foata-conjugated rotation U. A strict right-to-left minimum corresponds to a descending graph edge, reflected to (J(b),J(a)). A diagonal minimum is a fixed point separating smaller and larger labels in the canonical word. These cases give the reflected bijection of minima. Transposing the graph exchanges right-to-left minima with left-to-right maxima, hence L(T(p)) = M(p).
[Source Section 5](https://arxiv.org/html/2610.40882v1#S5)

## Falsifier

A permutation at any positive size violating the displayed identity
under the specified composition would falsify the conjecture.

## Evidence

Lean represents the paper size as `n + 1`, its labels as zero-based
indices plus one, and its permutations as `Equiv.Perm (Fin (n + 1))`.
The declaration `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row12` gives the exact
pointwise identity.

## Triage

The universally quantified pointwise identity is the mathematical
target. The singleton case is included in the permutation type.
The source lemmas and propositions supply the credited invariants.

## ASSUMED-UNVERIFIED

The full dissertation of Sheridan-Rossi and literature priority beyond
the consulted sources remain unverified.
