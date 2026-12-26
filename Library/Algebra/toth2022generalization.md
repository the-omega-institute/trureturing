---
bibkey: toth2022generalization
authors: László Tóth
year: 2022
title: Another generalization of Euler's arithmetic function and Menon's identity
doi: 10.1007/s11139-020-00353-z
url: https://arxiv.org/abs/2006.12438v3
claim: Jordan's function of order k at n is the number of ordered k-tuples of integers from 1 to n whose greatest common divisor with n is one, and it equals n^k times the product of 1 - p^(-k) over the primes p dividing n.
strata_touched:
  - D5/S3/LinearAlgebra/Matrix/CornerSteps/CornerIndex
license: citation-only
triage: anchor
---

# The counting definition of Jordan's function

## Verified locator

- DOI: https://doi.org/10.1007/s11139-020-00353-z
- [arXiv:2006.12438v3](https://arxiv.org/abs/2006.12438v3), Section 1, first paragraph
- The Ramanujan Journal 57 (2022), 811-822

The introduction defines Jordan's function $J_{k}(n)$ as the number of ordered $k$-tuples of integers from $1$ to $n$ whose greatest common divisor together with $n$ is $1$. It recalls as well known that this function is multiplicative in $n$ and that $J_{k}(n) = n^{k} \prod_{p \mid n} (1 - p^{-k})$. The article then studies a different generalization of Euler's function.

## Relation to the formal statement

`card_unimodular_eq_jordanTotient` in `D5/S3/LinearAlgebra/Matrix/CornerSteps/CornerIndex` is this count. The tuples are vectors over $\mathbb{Z}/m$. The condition on the greatest common divisor is written as the existence of a vector $w$ with $w \cdot v = 1$, which is equivalent by Bezout's identity. The right side is the frozen function `J` in `D5/S3/Factorization/JordanCototientRecordLimitInfinity`, which is defined by the product.
