---
bibkey: chung2026centralbinomialgcd
authors: Chan-Liang Chung
year: 2026
title: "On the greatest common divisor of central binomial coefficients with coprime lower and upper indices"
doi: 10.48550/arXiv.2612.11603
url: https://arxiv.org/abs/2612.11603v1
claim: "Conjecture 5.2 asserts the central coprime binomial gcd equals np for every odd non-prime-power n > 2. The concluding Problem asks whether infinitely many even exceptions lie outside the form 2^r + 2."
strata_touched:
  - D5/S3/Arith/FactorialRatio/ChungCentralBinomialGcdRefutation
  - D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude
license: citation-only
triage: anchor
---

# Central binomial gcd with coprime indices

## Verified locator

https://arxiv.org/abs/2612.11603v1

[DOI 10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603)

- The maximum prime power, the empty gcd convention and the definition of $B_1(n)$ are on pages 2–3. [arXiv v1, pages 2–3](https://arxiv.org/pdf/2612.11603v1#page=2)
- Conjecture 5.2 is in §5 on page 10. [arXiv v1, page 10](https://arxiv.org/pdf/2612.11603v1#page=10)
- The infinitude clause of the concluding Problem is in §5 on page 11. [arXiv v1, page 11](https://arxiv.org/pdf/2612.11603v1#page=11)

## Source statements

The common definitions are formalized in `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude`.

Chung defines the central band in terms of the largest prime power $P=p^e\le n$ and the lower edge $b(n)=n-P$. On pages 2–3 the set $B_1(n)$ consists of the binomial coefficients $\binom{n}{k}$ for $b(n)<k<P$ and $\gcd(n,k)=1$.

Conjecture 5.2 (page 10)

> For every odd integer n > 2 that is not a prime power, gcd B₁(n) = np.

The concluding Problem (page 11) asks about even non-prime-powers with gcd different from $np$.

> Are there infinitely many such n not of the form 2^r + 2?
