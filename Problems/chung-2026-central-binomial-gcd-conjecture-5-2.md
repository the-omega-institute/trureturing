---
slug: chung-2026-central-binomial-gcd-conjecture-5-2
bibkey: chung2026centralbinomialgcd
doi: 10.48550/arXiv.2612.11603
url: https://arxiv.org/abs/2612.11603v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/FactorialRatio/ChungCentralBinomialGcdRefutation.result
---

# Chung Conjecture 5.2

## Problem

Chan-Liang Chung, arXiv:2612.11603v1, §5, [page 10](https://arxiv.org/pdf/2612.11603v1#page=10),

> For every odd integer n > 2 that is not a prime power, gcd B₁(n) = np.

The universal quantifier ranges over natural n greater than two, odd and not a prime power. For every maximal triple `P p e`, the asserted equality is `(B1 n P).gcd id = n * p`.

The common `MaxPrimePower` predicate requires a prime base, positive exponent, power equality, upper bound by n, and maximality among all such prime powers. `B1` is the finite image of the binomial coefficient on the strict central band with indices coprime to n. The gcd is the natural-number finite gcd.

## Motivation

The two source questions concern the dependence of the central binomial gcd on the prime base of the largest prime power in a row.

## Gap

The literature screen and exact source clause are recorded in [#41757](https://github.com/the-omega-institute/trureturing/issues/41757). No matching settlement was found within the searches recorded there.

## Route

At $n=3^{21}+3^6+3=10460353935$, a certified prime $10460353697$ bounds the maximal power. The predecessor row has only twelve possible index digit tuples with binomial coefficient indivisible by three. They violate the central band or coprimality. The binomial multiplicative identity gives divisibility by nine across the entire band, while $9$ does not divide $np$.

## Falsifier

The argument requires the maximal prime-power bound, the digit obstruction for every admissible index, and the strict difference in divisibility between the gcd and the proposed product.

## Evidence

The declaration `result : ¬ claim` gives the literal refutation. The corresponding Scribe binds the result to this problem with resolution Refuted. The source note is [chung2026centralbinomialgcd](../Library/Factorization/chung2026centralbinomialgcd.md).
