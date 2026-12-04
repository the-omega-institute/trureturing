---
slug: oeis-a289004-pell-greedy-rewrite-length-refutation
bibkey: kimberling2017a289004
doi: null
url: https://oeis.org/A289004
triage: theorem
motivation_gids:
  - D5/S1/Words/KimberlingA289004Refutation.result
---

# A289004 finite Pell word rewrite lengths

## Problem

Clark Kimberling's conjecture in the COMMENTS of [OEIS A289004, revision 15](https://oeis.org/A289004/internal?revision=15) states:

> Conjecture: a(n) is the number of letters (0's and 1's) in the n-th iterate of the mapping 00->0010, 01->001, 10->010, starting with 00; see A289001.

The A289001 program starts with $w_0=00$. In each pass it scans the original
input left to right, consumes both letters on a match, and copies one letter
and advances one position at an unmatched input position. This retains a
terminal singleton of either value. Let $L_n=|w_n|$.

The independent integer sequence $a$ starts at index zero with
$(2,4,7,11,18,31,52,89,151,257)$ and satisfies
$a_{n+10}=2a_{n+9}-a_{n+8}+2a_{n+6}-a_{n+5}+a_{n+3}-a_{n+2}-a_n$
for every $n\ge0$. The Mathematica vector and b-file place 151 at index 8
and 257 at index 9. The conjecture asserts $L_n=a_n$ for every $n\ge0$.
[A289001 program](https://oeis.org/A289001/internal) · [A289004 b-file](https://oeis.org/A289004/b289004.txt) · [Source note](../Library/Rewriting/kimberling2017a289004.md)

## Motivation

The finite iterates and the independent recurrence give two definitions of
the proposed lengths. The conjecture and its quantified interpretation are
registered as a first-tier external problem. [Issue #39405](https://github.com/the-omega-institute/trureturing/issues/39405)

## Gap

Dekking and Keane's Theorem 4 identifies the infinite Pell fixed point and
reports failure of two-block stability on even finite words. The finite
iterations in A289001 retain the terminal singleton. The related counting
argument in A293077 uses terminal removal. [Dekking–Keane, Theorem 4](https://arxiv.org/abs/2202.13548v2) · [A293077](https://oeis.org/A293077/internal)

## Route

Every iterate avoids consecutive ones. A pass therefore consumes aligned
pairs and copies at most one final letter. With $C_n$ the number of ones,
$e_n$ the size of the copied tail, and $t_n$ its number of ones, the counting
step gives $0\le t_n\le e_n\le1$, $2C_{n+1}=L_n-e_n+2t_n$,
$L_{n+1}=2L_n-C_n-e_n+t_n$, and $2L_{n+1}\ge3L_n-1$.

For the forward shift $X$, these identities bound
$((2X^2-4X+1)L)_n$ between $-3$ and $1$. Division of the A289004 recurrence
polynomial by $2X^2-4X+1$ and a Bézout identity give $L_n\le7095$
if the A289004 residual of $L$ vanishes at both $n$ and $n+1$. The growth
bound gives $L_{24}>10001$.

## Falsifier

If $L_i=a_i$ at every index from 24 through 35 inclusive, then the
A289004 recurrence residual of $L$ vanishes at 24 and 25. The resulting
bound $L_{24}\le7095$ contradicts $L_{24}>10001$. Thus there is at
least one index $i$ in that interval with $L_i\ne a_i$.

## Evidence

The source definitions are `rewrite`, `word`, and `a`. The closed
proposition `claim` states the all-index identity. The private
`interval_disagreement` establishes the bounded existence statement, and
the frozen theorem `result : ¬ claim` uses it to refute the conjecture.
[Lean](../D5/S1/Words/KimberlingA289004Refutation.lean) · [Blueprint](../Blueprint/D5/S1/Words/KimberlingA289004Refutation.md) · [Frozen state](../Golden/Frozen/state/D5/S1/Words/KimberlingA289004Refutation.lean.json)

## Triage

| Conclusion | Status |
| --- | --- |
| The retained-terminal rewrite lengths equal the A289004 recurrence at every index | Refuted by `result` |
| A disagreement occurs at some index from 24 through 35 inclusive | Proved by `interval_disagreement` |
| The first index of disagreement and a corrected exact recurrence for the finite lengths | Unverified |

The two count identities describe how the tail affects the length and ones
counts. Once the length exceeds 7095, at least one of the two
consecutive A289004 recurrence equations fails for the actual lengths. The finite-length assertions for the separate tables A289035 and
A289239 remain outside the settlement. [A289035](https://oeis.org/A289035/internal) · [A289239](https://oeis.org/A289239/internal)

## ASSUMED-UNVERIFIED

The first disagreement, any prior disagreements, and worldwide priority
remain unverified. The written refutation, polynomial arithmetic, and
checks of the published recurrence table preceded the public registration.
The first recorded Lean probe followed it. The registration was prospective
for targeted rewrite computation and Lean. [Issue #39405](https://github.com/the-omega-institute/trureturing/issues/39405)
