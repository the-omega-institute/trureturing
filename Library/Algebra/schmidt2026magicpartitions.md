---
bibkey: schmidt2026magicpartitions
authors: Maxie Dion Schmidt
year: 2026
title: "Magic partition functions: Sign smoothing convolutions with Dirichlet invertible arithmetic functions"
doi: 10.48550/arXiv.2603.06890
url: https://arxiv.org/abs/2603.06890v1
claim: "Theorem 1.4 asserts eventual sign alternation for the reciprocal partition convolution and eventual sign constancy for the distinct-part partition convolution under a positive-input growth condition."
strata_touched:
  - D5/S3/Arith/DirichletInverse/SchmidtBoundedCorrection
  - D5/S3/Arith/DirichletInverse/SchmidtPartitionKernels
license: citation-only
triage: anchor
---

# Schmidt on growth-restricted signs of partition convolutions

## Verified locator

Maxie Dion Schmidt, *Magic partition functions: Sign smoothing convolutions with Dirichlet invertible arithmetic functions*, arXiv:2603.06890v1. The SHA-256 of the checked PDF is `8a8129eb4f528a6fac3560bc691fd7cac87d06eac9e9d25cda0acef3db79b1c0`. [Versioned record](https://arxiv.org/abs/2603.06890v1) · [DOI](https://doi.org/10.48550/arXiv.2603.06890)

- Section 1.1, printed p. 1, defines Dirichlet convolution and gives the inverse value at one as $1/f(1)$. The text uses $f(1)\ne 1$ in the sentence introducing invertibility and $f(1)\ne 0$ for the inverse formula on printed p. 2. The bounded inputs in the correction have $f(1)=2$, so both conditions hold. [pp. 1–2](https://arxiv.org/pdf/2603.06890v1#page=1)
- Definition 1.1, (3a) and (3b), printed p. 2, gives the distinct-part Euler product and its ordinary reciprocal. Remark 1.2, (4b), displays the alternating sign factor in the asymptotic for $q^*(n)$. [p. 2](https://arxiv.org/pdf/2603.06890v1#page=2)
- Definition 1.3, (5a) and (5b), printed p. 3, uses $q$ for $c_1$ and $q^*$ for $c_2$, each summing from $j=1$ through $j=n$ with no exterior sign. Theorem 1.4 takes the sign of zero to be $+1$, requires $f(n)\ge1$, and prints $f(n)\ll q^*(n)$. Part (A) asserts `sgn(c₂[f⁻¹](n+1)) = −sgn(c₂[f⁻¹](n))` eventually. Part (B) asserts eventual constancy of `sgn(c₁[f⁻¹](n))`. The correction uses the magnitude interpretation of the Vinogradov bound. [p. 3](https://arxiv.org/pdf/2603.06890v1#page=3)

## Correction

The bounded correction is tracked under issue #37562. Its registered input takes values 2 and 4 and has a public Mellin–Landau proof. The dossier gives the elementary dyadic proof for the distinct input taking values 2 and 10 under the same source conventions. [Issue #37562](https://github.com/the-omega-institute/trureturing/issues/37562) · [Public analytic proof](https://github.com/the-omega-institute/trureturing/issues/37562#issuecomment-7311609876) · [Correction dossier](../../Problems/schmidt-2026-bounded-sign-smoothing-correction.md)
