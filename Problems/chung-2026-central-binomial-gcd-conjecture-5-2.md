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

In the [even infinitude module](../Blueprint/D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.md), the common `MaxPrimePower` predicate requires a prime base, positive exponent, power equality, upper bound by n, and maximality among all such prime powers. `B1` is the finite image of the binomial coefficient on the strict central band with indices coprime to n. The gcd is the natural-number finite gcd.

## Motivation

The two source questions concern the dependence of the central binomial gcd on the prime base of the largest prime power in a row.

## Gap

The literature screen and exact source clause are recorded in [#41757](https://github.com/the-omega-institute/trureturing/issues/41757). No matching settlement was found within the searches recorded there.

## Route

At $n=3^{21}+3^6+3=10460353935$, the certified prime $10460353697$ is a lower bound on the maximal power, and neither $n$ nor $n-1$ is a prime power. The predecessor row has only twelve possible index digit tuples with binomial coefficient indivisible by three. They violate the central band or coprimality. The binomial multiplicative identity gives divisibility by nine across the entire band, while $9$ does not divide $np$.

## Falsifier

The argument requires the maximal prime-power bound, the digit obstruction for every admissible index, and the strict difference in divisibility between the gcd and the proposed product.

## Evidence

The declaration `result : ¬ claim` gives the literal refutation. The corresponding Scribe binds the result to this problem with resolution Refuted. The source note is [chung2026centralbinomialgcd](../Library/Digit/chung2026centralbinomialgcd.md).

## Triage

A theorem-level refutation of the universal equality in Conjecture 5.2 on page 10. The proof uses the strict band and every maximal prime-power triple at the specified odd row. Which other odd rows are exceptions and what their exact prime valuations are remain beyond this refutation. Section 5 also asks separate questions about prime-power gaps and the family $2^r+2$ in Conjectures 5.1 and 5.3.

## ASSUMED-UNVERIFIED

Priority beyond the searched material is unverified. The recorded screen covered the versioned paper, related literature, repository definitions and frozen declarations, and GitHub issues and pull requests. OpenAlex and Semantic Scholar returned HTTP 429. The proof establishes a divisibility obstruction and does not determine the exact gcd at the counterexample. [Search scope and arithmetic evidence](https://github.com/the-omega-institute/trureturing/issues/41757)
