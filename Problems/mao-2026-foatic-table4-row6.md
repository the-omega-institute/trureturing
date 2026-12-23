---
slug: mao-2026-foatic-table4-row6
bibkey: mao2026foatic
doi: null
url: https://arxiv.org/abs/2610.40882v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.canonical_ends_max_iff_fixes_max
---

# Mao's Foatic telescoping conjecture for inversion–dihedral, row 6

## Problem

For every positive integer \(N\) and \(p\in S_N\), let \(F\) flatten
the canonical cycles, including singleton cycles, each written with its
maximum first and ordered by increasing maxima. Let \(I(p)=p^{-1}\),
\(J(i)=N+1-i\), \(Q^2(p)=J\circ p\circ J\), and
\(D=Q^2\circ I\). Write \(A(p)=[p(1)=1]\) and \(B(p)=[p(N)=N]\).
Table 4 row 6 of Section 7 asserts that for \(T=D\circ F^{-1}\circ I\circ F\),
$$
A(p)-B(p)=A(p)-A(T(p)).
$$
[Versioned Table 4](https://arxiv.org/html/2610.40882v1#S7.T4)

The caption of Table 4 also conjectures the potential \(-B\) for rows
5–7. For the same row 6 action, every positive size and every permutation,
this gives
$$
A(p)-B(p)=-B(p)-(-B(T(p))).
$$

## Motivation

The first fixed-point indicator is the proposed potential and the constant is zero.
Summing the pointwise differences around a Foatic orbit cancels them.
[Preregistration #41837](https://github.com/the-omega-institute/trureturing/issues/41837)

## Gap

The caption reports exact checks at sizes 4 through 7. Section 7
conjectures the indicated pointwise potential at arbitrary size.
La Croix and Roby's earlier Foatic work concerns orbit averages.
[Earlier paper](https://arxiv.org/abs/2008.03292v1)

## Route

The canonical Foata word begins with 1 exactly when the permutation fixes 1, and ends with N exactly when it fixes N. Inverting the word preserves these endpoint conditions. Applying the outer dihedral map exchanges the endpoints, yielding A(T(p)) = B(p) and B(T(p)) = A(p). The caption also proposes the potential −B, which gives A(p) − B(p) = −B(p) + B(T(p)).
[Source Section 5](https://arxiv.org/html/2610.40882v1#S5)

## Falsifier

A permutation at any positive size violating either displayed identity
under the specified composition would falsify the corresponding potential
conjecture.

## Evidence

Lean represents the paper size as `n + 1`, its labels as zero-based
indices plus one, and its permutations as `Equiv.Perm (Fin (n + 1))`.
The declaration `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6` gives the exact
pointwise identity. The companion declaration
`D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6_caption` gives the alternate potential.

## Triage

The universally quantified pointwise identity is the mathematical
target. The singleton case is included in the permutation type.
The source lemmas and propositions supply the credited invariants.

## ASSUMED-UNVERIFIED

The full dissertation of Sheridan-Rossi and literature priority beyond
the consulted sources remain unverified.
