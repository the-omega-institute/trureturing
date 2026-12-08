---
slug: chung-2026-central-binomial-gcd-even-infinitude
bibkey: chung2026centralbinomialgcd
doi: 10.48550/arXiv.2612.11603
url: https://arxiv.org/abs/2612.11603v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.result
---

# Chung's infinitude question for even exceptions

## Problem

Chan-Liang Chung, arXiv:2612.11603v1, §5, [page 11](https://arxiv.org/pdf/2612.11603v1#page=11),

> Are there infinitely many such n not of the form 2^r + 2?

The set consists of natural n with `2 ≤ n`, `Even n`, `¬ IsPrimePow n`, `∀ s : ℕ, n ≠ 2 ^ s + 2`, and `∀ P p e, MaxPrimePower n P p e → (B1 n P).gcd id ≠ n * p`. The number two is itself a prime power, so the lower bound agrees with the original domain.

In the [even infinitude module](../Blueprint/D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.md), the common `MaxPrimePower` predicate requires a prime base, positive exponent, power equality, upper bound by n, and maximality among all such prime powers. `B1` is the finite image of the binomial coefficient on the strict central band with indices coprime to n. The gcd is the natural-number finite gcd.

## Motivation

The two source questions concern the dependence of the central binomial gcd on the prime base of the largest prime power in a row.

## Gap

The literature screen and exact source clause are recorded in [#41758](https://github.com/the-omega-institute/trureturing/issues/41758). No matching settlement was found within the searches recorded there.

## Route

For each cutoff choose an odd exponent $t$ and the first positive $j$ with $3^{9j}>2^{t+14j}$. With $r=t+14j$ and $a=r-2$, the crossing power is strictly between $2^r$ and the resulting row $n=5\cdot2^a+2$. Since $n<2^{r+1}$, every maximal power has odd prime base. The four possible odd indices with an odd predecessor coefficient violate the central band or share a factor of three with the row. The gcd is divisible by four, whereas $np$ has exactly one factor of two. The construction is unbounded.

## Falsifier

The argument requires the maximal prime-power bound, the digit obstruction for every admissible index, and the strict difference in divisibility between the gcd and the proposed product.

## Evidence

The declaration `result` proves `Set.Infinite` of the exact even exceptional set. Its unbounded construction proves existence of a larger row for every natural cutoff. The corresponding Scribe binds the result to this problem with resolution Proved. The source note is [chung2026centralbinomialgcd](../Library/Digit/chung2026centralbinomialgcd.md).

For each constructed row, `max_exists` supplies a maximal prime power. The index $k=2\cdot 2^a+1$ lies in the strict band for every maximum and is coprime to $n$ by $5k-2n=1$. The four-slot audit for `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.max_exists` is tracked in [#41781](https://github.com/the-omega-institute/trureturing/issues/41781).

## Triage

A theorem-level affirmative answer to the infinitude clause of the three-part Problem on page 11. The full classification of the even exceptions and the bound $\delta_q(n)\le 2$ for all such rows and primes remain open in this delivery.

## ASSUMED-UNVERIFIED

Priority beyond the versioned source and the recorded repository and GitHub searches is unverified. Forward citation coverage was limited. The proof gives a divisibility obstruction, leaving the exact gcds of the constructed rows and any uniform upper bound for their extra prime exponents undetermined. [Search scope and arithmetic evidence](https://github.com/the-omega-institute/trureturing/issues/41758)
