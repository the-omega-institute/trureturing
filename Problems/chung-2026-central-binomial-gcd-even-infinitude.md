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

The common `MaxPrimePower` predicate requires a prime base, positive exponent, power equality, upper bound by n, and maximality among all such prime powers. `B1` is the finite image of the binomial coefficient on the strict central band with indices coprime to n. The gcd is the natural-number finite gcd.

## Motivation

The two source questions concern the dependence of the central binomial gcd on the prime base of the largest prime power in a row.

## Gap

The literature screen and exact source clause are recorded in [#41758](https://github.com/the-omega-institute/trureturing/issues/41758). No matching settlement was found within the searches recorded there.

## Route

For each cutoff choose an odd exponent $t$ and the first positive $j$ with $3^{9j}>2^{t+14j}$. With $r=t+14j$ and $a=r-2$, the resulting row $n=5\cdot2^a+2$ has a maximal power larger than $2^r$. Its prime base is odd. The four possible odd indices with an odd predecessor coefficient violate the central band or share a factor of three with the row. The gcd is divisible by four, and $np$ is not. The construction is unbounded and all its rows have a nonempty central band.

## Falsifier

The argument requires the maximal prime-power bound, the digit obstruction for every admissible index, and the strict difference in divisibility between the gcd and the proposed product.

## Evidence

The declaration `result` proves `Set.Infinite` of the exact even exceptional set. Its unbounded construction proves existence of a larger row for every natural cutoff. The corresponding Scribe binds the result to this problem with resolution Proved. The source note is [chung2026centralbinomialgcd](../Library/Factorization/chung2026centralbinomialgcd.md).
