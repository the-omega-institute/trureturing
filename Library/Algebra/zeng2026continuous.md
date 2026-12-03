---
bibkey: zeng2026continuous
authors: Jiang Zeng
year: 2026
title: "Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation"
doi: 10.48550/arXiv.2610.19548
url: https://arxiv.org/html/2610.19548v3
claim: "Section 9 asks for an explicit coefficientwise-positive formula for the interior coefficients of arbitrary-order Hankel minors. Theorem 4.1 fixes the normalization, degree and extreme coefficients, including for the associated Jacobi tails."
strata_touched:
  - D5/S3/Quantum/Schatten/CompoundMatrices
license: citation-only
triage: anchor
---

# Zeng's continuous Narayana interpolation

## Verified locator

DOI 10.48550/arXiv.2610.19548. The DOI resolves to the arXiv record. The cited
revision is arXiv:2610.19548v3, dated October 20, 2026.
URL https://arxiv.org/html/2610.19548v3.
[Versioned abstract](https://arxiv.org/abs/2610.19548v3)

- §9, “Concluding remarks and further directions,” begins on printed p. 20.
  The paragraph beginning “The classical Gegenbauer approach” is on p. 21
  and asks, “A natural open problem is an explicit coefficientwise-positive formula for
  their interior coefficients.” The paragraph refers to arbitrary-order
  Hankel minors and their normalization in Theorem 4.1.
  [§9 paragraph](https://arxiv.org/html/2610.19548v3#S9.p3) ·
  [PDF p. 21](https://arxiv.org/pdf/2610.19548v3#page=21)
- §1, (1.1)–(1.2) and Theorem 1.2, give the original row polynomials and
  Hankel positivity. §3, (3.3) and (3.5), identify their Jacobi representation
  and define the associated tails. Lemma 3.1 and (3.4) give the leading
  reference continuants for positive θ and their separate value at θ = 0.
  Theorem 3.2 covers Hankel positivity for every θ ≥ 0 and every tail.
  [Original rows](https://arxiv.org/html/2610.19548v3#S1.E1) ·
  [Theorem 1.2](https://arxiv.org/html/2610.19548v3#S1.Thmtheorem2) ·
  [Jacobi moments](https://arxiv.org/html/2610.19548v3#S3.E3) ·
  [Lemma 3.1](https://arxiv.org/html/2610.19548v3#S3.Thmtheorem1) ·
  [Tails](https://arxiv.org/html/2610.19548v3#S3.E5) ·
  [Theorem 3.2](https://arxiv.org/html/2610.19548v3#S3.Thmtheorem2)
- §2, Lemma 2.1, gives the telescoping identity (2.4). Theorem 2.2 uses
  tridiagonal minor factorization, and Proposition 2.4 gives the output
  transfer and Hankel factorization (2.8). §4, Theorem 4.1, gives the
  normalization and extreme coefficients in (4.1)–(4.2). Its proof gives a
  finite sum in (4.3) that still contains output minors. Remark 4.2 gives
  a failure of gamma positivity.
  [Telescoping](https://arxiv.org/html/2610.19548v3#S2.Thmtheorem1) ·
  [Continuant criterion](https://arxiv.org/html/2610.19548v3#S2.Thmtheorem2) ·
  [Output transfer](https://arxiv.org/html/2610.19548v3#S2.Thmtheorem4) ·
  [Theorem 4.1](https://arxiv.org/html/2610.19548v3#S4.Thmtheorem1) ·
  [Remark 4.2](https://arxiv.org/html/2610.19548v3#S4.Thmtheorem2)

## Source scope

The author uses \(t\) as the polynomial indeterminate. In \(\mathbb R[X]\)
it corresponds to \(X\). The Jacobi edge indexed by \(h\ge 1\) joins
heights \(h-1\) and \(h\). A tail of index \(r\ge 0\) starts at original
height \(r\), so its first lower entry is \(X\rho_{r+1}(\theta)\).
For \(r=0\), (3.3) identifies the moment with the row polynomial (1.2).
Theorem 4.1 applies to the original sequence and its associated tails.

For \(k\) increasing row indices \(I\) and column indices \(J\), the author
factors the actual determinant as \(X^{\binom{k}{2}}F_{I,J}\). Equation
(4.2) gives equal positive coefficients at degree zero and degree
\(\sum I+\sum J-2\binom{k}{2}\) of \(F_{I,J}\). The question asks for an
explicit nonnegative sum for the remaining coefficients in between.
The working expansion for #36689 replaces the output determinants in (4.3)
by sums over subset chains, local tridiagonal factors, matchings and
reference degrees. The formula and its proof obligations are in the
[problem dossier](../../Problems/zeng-2026-continuous-narayana-interior-coefficients.md).

## Related formulas

Li, Li, Yang and Zhang, Theorem 4.2, give a positive expression for the
Hankel minors of the type \(B\) Narayana polynomials, the case
\(\theta=0,r=0\) in (3.7). Zeng's companion on the \(q\)-interpolation,
Corollary 2.3 and Theorem 3.1, gives a shifted continuant recursion and
extreme coefficients in its own setting. These are the closest results
identified in the bounded literature screen.
[Li–Li–Yang–Zhang, Theorem 4.2](https://arxiv.org/pdf/2107.10608v1#page=15) ·
[Zeng, companion v2](https://arxiv.org/html/2610.28691v2)
