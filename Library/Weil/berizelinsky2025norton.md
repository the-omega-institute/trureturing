---
bibkey: berizelinsky2025norton
authors: Beri and Zelinsky
year: 2025
title: "On near superperfect numbers, the Goormaghtigh conjecture, and Mertens’ theorem"
doi: 10.48550/arXiv.2505.08160
url: https://arxiv.org/abs/2505.08160v2
claim: "Page 8, Question 6 asks whether a(n)-KS(n) tends to infinity, where a uses factors p/(p-1) and KS uses factors p/(p-1)+1/p^2 with strict threshold 2."
strata_touched:
  - D5/S3/Arith/Abundancy/BeriZelinskyQuestion6
license: citation-only
triage: anchor
---

# Norton and perturbed prime-product thresholds

## Source statement

Beri and Zelinsky, arXiv:2505.08160v2, page 8:

> Question 6. Is lim_{n→∞} a(n) − KS(n) = ∞?

With p_n the n-th prime and p_1=2, a(n) is the least positive k for which

$$
\prod_{r=n}^{n+k-1}\frac{p_r}{p_r-1}>2.
$$

Equation (12) has a fixed upper endpoint and an unbound prime index in
the additive term. Using the per-prime perturbation from the proof of
Theorem 3, the corrected interpretation makes KS(n) the least positive
k for which

$$
\prod_{r=n}^{n+k-1}
  \left(\frac{p_r}{p_r-1}+\frac1{p_r^2}\right)>2.
$$

These are strict threshold lengths over consecutive primes. The source
lists KS(3)=5. With the factors above the fifth product is below 2 and
the sixth exceeds 2, giving KS(3)=6.

## Verified locator

- DOI: 10.48550/arXiv.2505.08160
- URL: https://arxiv.org/abs/2505.08160v2
- Locator: page 8, Question 6 and the definitions of a and KS.
