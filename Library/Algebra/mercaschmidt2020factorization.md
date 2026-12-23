---
bibkey: mercaschmidt2020factorization
authors: Mircea Merca, Maxie D. Schmidt
year: 2020
title: "Factorization Theorems for Generalized Lambert Series and Applications"
doi: 10.1007/s11139-018-0095-7
url: https://arxiv.org/abs/1712.00611v1
claim: "Remark 2.7, equation (5), conjectures an inverse-entry formula for the degenerate Lambert series with denominator 1-q^(2k+1) and numerator q^k. The following weighted correction explicitly lists row 58."
strata_touched:
  - D5/S3/Combinatorics/Partitions/OrdinaryEulerProduct
license: citation-only
triage: anchor
---

# Merca–Schmidt on generalized Lambert factorization

## Verified locator

The journal metadata identifies the article by DOI `10.1007/s11139-018-0095-7`. The equation scope is arXiv:1712.00611v1, at the declared URL <https://arxiv.org/abs/1712.00611v1>. Remark 2.7 defines the degenerate factorization on p. 8 and gives the unweighted conjecture in equation (5) on p. 9, followed by the weighted correction that lists row 58. The Springer version-of-record equation remains unverified. [Journal metadata](https://doi.org/10.1007/s11139-018-0095-7) · [Remark 2.7, equation (5)](https://arxiv.org/pdf/1712.00611v1#page=9)

## Source and scope

- Mircea Merca and Maxie D. Schmidt, *Factorization Theorems for Generalized Lambert Series and Applications*, **The Ramanujan Journal** 51(2), 391–419 (2020), online 2019. The inspected manuscript is arXiv:1712.00611v1, 2 December 2017. Theorem 2.5 is on p. 6, Remark 2.7 on pp. 7–9, equation (5) and the weighted exceptional-row list on p. 9, and Theorem 3.1 on pp. 10–11. [Versioned manuscript](https://arxiv.org/pdf/1712.00611v1) · [Journal metadata](https://doi.org/10.1007/s11139-018-0095-7)
- Maxie Dion Schmidt, *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*, Georgia Institute of Technology dissertation (2022), arXiv:2209.12287v1, 25 September 2022. Theorem 2.24 is on printed p. 30 (PDF p. 47), Conjecture 2.26 equation (10) on printed p. 31 (PDF p. 48), and Theorem 2.27 on printed pp. 31–32 (PDF pp. 48–49). The Georgia Tech deposit independently reproduces equation (10) and Theorem 2.27. [Versioned manuscript](https://arxiv.org/pdf/2209.12287v1#page=48) · [Dissertation deposit](https://hdl.handle.net/1853/67248) · [Deposited PDF](https://repository.gatech.edu/server/api/core/bitstreams/fe2f8ce4-73ab-46cb-a58d-bdaa9b005ab6/content)

The original input is $\sum_{j\ge1}a_jq^j/(1-q^{2j+1})$ and the product is $C(q)=(q;q)_\infty$. Thus $S_{n,k}=[q^{n-k}]C(q)/(1-q^{2k+1})$ for $1\le k\le n$. The two printed right-hand sides agree, including the gates and inclusive summation bounds. For the weighted denominator $1-wq^{2j+1}$, the authors propose the two sums with additional $w^i$ weights and an additive polynomial $p_{n,k}(w)$. Row 58 appears explicitly in their exceptional-row list $\{13,22,31,37,40,49,52,58,62,67,73,\ldots\}$. [Remark 2.7, p. 9](https://arxiv.org/pdf/1712.00611v1#page=9)

## Prior work and mathematical correspondence

The inverse mechanism is classical Möbius inversion, already available in the ordinary and generalized Lambert factorization theorems of Merca and Schmidt. The following are the directly relevant sources.

- Mircea Merca and Maxie D. Schmidt, *New Factor Pairs for Factorizations of Lambert Series Generating Functions*, arXiv:1706.02359 (2017), Theorem 3.3, pp. 10–11. It gives the generic inverse with coefficients of $1/C$ and a Dirichlet convolution kernel. Section 4.2.1 considers equal numerator and denominator exponents $2j+1$ and weighting, using its own indexing. [Preprint](https://arxiv.org/pdf/1706.02359#page=10)
- Merca and Schmidt's *Factorization Theorems*, Theorem 3.1, and Schmidt's dissertation, Theorem 2.27, give the equal-exponent convolution mechanism. With the variable $z$, take $\mathcal C(z)=C(z^2)$ and the odd-supported input $G(z)=\sum_{j\ge1}a_jz^{2j+1}/(1-z^{2j+1})$. Its odd part is $zL_a(1,0,2,1;z^2)$. The even multiplier $\mathcal C$ and its reciprocal preserve parity. The ordinary convolution inverse kernel $\mu$ restricts to the odd indices $M=2n+1$, $K=2k+1$. The term at divisor $d$ has coefficient $[z^{d-K}]\mathcal C^{-1}=p((d-1)/2-k)$, with negative arguments set to zero. The input at exponent 1 is zero. This supplies the corrected all-entry formula by specialization of the earlier mechanism. The minus-beta convention of dissertation equation (9) gives the same series by taking $(\alpha,\beta)=(2,1)$, $g(1)=0$, and $g(j+1)=a_j$. [Theorem 3.1](https://arxiv.org/pdf/1712.00611v1#page=10) · [Theorem 2.27](https://arxiv.org/pdf/2209.12287v1#page=48)
- Theorem 2.5 and dissertation Theorem 2.24 have the printed premise $1\le\beta<\alpha$, so $(1,0)$ lies outside that premise. The coefficient definition follows directly from multiplication of the degenerate series by the Euler product. [Theorem 2.5](https://arxiv.org/pdf/1712.00611v1#page=6) · [Theorem 2.24](https://arxiv.org/pdf/2209.12287v1#page=47)
- The earlier *Generating Special Arithmetic Functions by Lambert Series Factorizations* and *New Recurrence Relations and Matrix Equations for Arithmetic Functions Generated by Lambert Series* give ordinary Lambert identities and the latter includes an equal-exponent odd-index example. Merca and Schmidt's *The partition function p(n) in terms of the classical Möbius function* concerns partition decompositions using the Möbius function and part multiplicities. [arXiv:1706.00393](https://arxiv.org/pdf/1706.00393) · [arXiv:1701.06257](https://arxiv.org/pdf/1701.06257) · [Partition-function article](https://doi.org/10.1007/s11139-017-9988-0)
- Schmidt's *A Catalog of Interesting and Useful Lambert Series Identities*, §2.4.1–2 (pp. 8–10 of the published 2026 PDF), describes the ordinary and generalized inverse formulas and cites Merca–Schmidt as [11]. [Published §2.4](https://combinatorialpress.com/article/ojac/vol21/a-catalog-of-interesting-and-useful-lambert-series-identities.pdf#page=8) · [DOI](https://doi.org/10.61091/ojac21-01)

## Explicit calculation and credit

For all $1\le k\le n$, the written coefficient proof gives

$$
(S^{-1})_{n,k}=\sum_{d\mid 2n+1}\mu((2n+1)/d)\,p((d-1)/2-k).
$$

At $(58,1)$ the sum equals $614154-385-3+1=613767$, and independent forward substitution gives the same integer. The printed expression equals $614154-396+8=613766$. The weighted correction to the authors' two sums in row 58 is

$$
(w^2-w)p(6-k)+(2w^7-w^6)p(1-k),\qquad 1\le k\le58.
$$

At $w=1$ its value is $[k=1]$. Credit for identifying the weighted exceptional row belongs to Merca and Schmidt, and credit for the general inverse mechanism belongs to the classical inversion identity and the authors' prior theorems. The explicit evaluation of that row and original-index specialization are the written results in issue #37525. Its initial body credits GPT Pro with proposing the witness and reports the coordinator's direct Euler-product and triangular-solve computation. The issue's public source review supplies the complete proof and independent arithmetic verification. [Problem and proof](../../Problems/merca-schmidt-degenerate-lambert-inverse.md) · [Issue #37525](https://github.com/the-omega-institute/trureturing/issues/37525) · [Written proof](https://github.com/the-omega-institute/trureturing/issues/37525#issuecomment-7310752038)

## Literature boundary

The bounded source review included the backward references above, the five forward DOI citations from OpenCitations and Crossref, arXiv and Crossref targeted title, author and keyword queries, and the later catalog. Accessible forward texts include *Partitions and elementary symmetric polynomials*, *Factorization theorems for relatively prime divisor sums, GCD sums and generalized Ramanujan sums*, and *On the Sum of Parts in the Partitions of n into Distinct Parts*. The publisher abstract and metadata were available for *Generalized Lambert Series and Euler's Pentagonal Number Theorem* and *A Theta Identity of Gauss Connecting Functions from Additive and Multiplicative Number Theory*, with full texts unavailable to the review. The search found the general inverse mechanism but no explicit earlier occurrence of the unweighted $(58,1)$ discrepancy or identical formula in its original indices within the inspected material. [Forward citation index](https://opencitations.net/index/api/v2/citations/doi:10.1007/s11139-018-0095-7) · [arXiv:2408.13346v1](https://arxiv.org/pdf/2408.13346v1) · [arXiv:1810.08373v3](https://arxiv.org/pdf/1810.08373v3) · [Distinct-parts paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0004972720001422) · [Generalized Lambert series](https://doi.org/10.1007/s00009-020-01663-8) · [Theta identity](https://doi.org/10.1007/978-3-030-84304-5_9)

The accessible arXiv and Georgia Tech versions establish the scope of the refutation. The Springer version of record was available only as a preview with bibliographic metadata, so its equations are unverified. Google Scholar and MathSciNet access and Semantic Scholar and OpenAlex query coverage were limited. Priority for the explicit witness and the indexed formula remains undetermined. Neither a smallest-witness claim nor a global novelty claim follows from this review.
