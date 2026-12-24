---
slug: peet-2026-harshad-base-24
bibkey: peet2026harshad
doi: 10.48550/arXiv.2612.12178
url: https://arxiv.org/abs/2612.12178v1
triage: theorem
motivation_gids:
  - D5/S1/Digit/Admissibility/WuLouPermutationInvariantNivenDigitSum
---

## Problem

Start at $a_0=1$ in base 24. A successive term $n$ must differ from its parent $a$, its digit sum $\sigma_{24}(n)$ must divide it, and $n/\sigma_{24}(n)=a$. The target is to attain 27 edges, bound every legal finite path by 27 edges, and exclude infinite legal sequences. The sharp maximum is 28 terms including the root. [Issue #44367](https://github.com/the-omega-institute/trureturing/issues/44367) · [Paper, §2](https://arxiv.org/pdf/2612.12178v1#page=2)

## Motivation

Digit-sum divisibility restricts Niven numbers. Here the quotient itself determines the preceding term, so an exhaustive successor rule gives exact reachability from the root. [Related decimal Niven result](../D5/S1/Digit/Admissibility/WuLouPermutationInvariantNivenDigitSum.lean)

## Gap

Table 1 of the paper covers bases 2 through 18 for root 1. The base-24 question needs an exhaustive bound on the multipliers at every reachable parent before a finite search can establish termination. [Table 1](https://arxiv.org/pdf/2612.12178v1#page=10)

## Route

For positive $a<24^d$ with $d\le42$, a legal multiplier $m$ with $k$ digits satisfies $m\le23(d+k)$. If $k\ge4$, then $24^{k-1}>23(42+k)$, contradicting $24^{k-1}\le m$. Thus it suffices to test $2\le m\le23(d+3)$. The congruence modulo 23 discards only non-solutions, and every candidate product is below $24^{45}$, so the digit-sum evaluation has sufficient fuel. At each depth the exact successor list is checked against the next frontier, starting with the single root.

## Falsifier

A legal path of 28 edges would refute the upper bound. A legal successor outside the certified range for a checked parent would invalidate the proposed exhaustive checker. Attainment requires a legal endpoint at depth 27.

## Evidence

The successor equivalence and exact frontier recurrence support admission as an escape witness. The depth-27 frontier supplies an endpoint and the depth-28 frontier is empty. The public Lean statement combines attainment, the upper bound, and nonexistence of an infinite sequence by taking its prefix through depth 28. [Lean source](../D5/S3/Arith/Digits/HarshadBaseTwentyFour.lean) · [Blueprint source](../Blueprint/D5/S3/Arith/Digits/HarshadBaseTwentyFour.scribe.cs)

## Triage

The result is scoped to base 24 and root 1. The all-base termination conjecture remains open. [Conjecture 7.1](https://arxiv.org/pdf/2612.12178v1#page=11)

## ASSUMED-UNVERIFIED

Full forward-citation coverage and publication priority for the sharp base-24 bound remain unverified.
