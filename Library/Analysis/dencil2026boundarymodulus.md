---
bibkey: dencil2026boundarymodulus
authors: J. A. D. Miuran Dencil
year: 2026
title: Boundary modulus monotonicity and sharp parameter classification for terminating hypergeometric polynomials
doi: 10.48550/arXiv.2612.04540
url: https://arxiv.org/abs/2612.04540v1
claim: "Conjecture 24.1 asserts that the sign polynomial attains its minimum at the left endpoint for every odd degree at least three and every parameter in (1,2]."
strata_touched:
  - D5/S3/Analytic/Polynomial/DencilEndpointMinimum
  - D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne
license: citation-only
triage: anchor
---

# Dencil's odd-degree endpoint minimum

## Verified locator

[DOI 10.48550/arXiv.2612.04540](https://doi.org/10.48550/arXiv.2612.04540) · [arXiv version 1](https://arxiv.org/abs/2612.04540v1)

Conjecture 24.1, §24, p. 42, [versioned text](https://arxiv.org/html/2612.04540v1#S24.Thmtheorem1).
Theorem 23.1 concerns the degree-dependent threshold parameter. Section 5
introduces the sign polynomial using the finite coefficient correlations.

## Mathematical correspondence

The terminating hypergeometric polynomial has coefficients

$$c_j=\frac{(-\alpha)_j(-n)_j}{(1-\alpha-n)_j j!}.$$

The negative lag correlation in Lean is
$\beta_k=-\sum_{j=1}^{n-k}c_jc_{j+k}$, so the sign polynomial is
$Q_{\alpha,n}(x)=\sum_{k=1}^{n-1}k\beta_k U_{k-1}(x)$.
The Lean definition `DencilEndpointMinimum.conjecture` preserves the odd
degree condition, the weak inequality, and both closed interval endpoints.
