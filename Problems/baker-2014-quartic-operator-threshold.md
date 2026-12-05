---
slug: baker-2014-quartic-operator-threshold
bibkey: baker2014anisotropic
doi: 10.1007/s11117-015-0342-8
url: https://arxiv.org/abs/1311.7094v2
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis
---

# Baker's quartic integral operator

## Problem

Charles E. Baker, *On the Positive-Definiteness of an Anisotropic Operator*,
arXiv:1311.7094v2 (30 June 2014), §4.4, p. 13, asks:

> Open Problem. Determine whether or not Kₜ,ₐ admits a negative eigenvalue for
> t = 2 and 0 < a ≤ 12 =: a₀(2).

The author PDF, equation (1), defines the normalized kernel
\(k_a(x,y)=[\pi(1+(x-y)^2+a(x^2+y^2)^2)]^{-1}\) at \(t=2\).
Equation (2) uses complex Gram coefficients. The question asks for the
sign classification for each parameter in the indicated interval.
[Exact source](https://arxiv.org/pdf/1311.7094v2)

## Motivation

The frozen module `D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis`,
in particular `le_re_of_positiveDefinite`, obtains an imaginary-radius
obstruction to positivity of a real positive definite function via its
analytic extension. Baker's non-translation-invariant kernel requires
a two-variable Gram argument. The frozen theorem is a related example
of the method. The proof here constructs its own analytic return
from complex nodes to the real trace.

Mityagin–Sobolev equations (1)–(2) with \(\Theta=(x^2+y^2)^2\)
and \(a=\beta^2\), and §6.2 give the precursor question.
[Source](https://arxiv.org/pdf/1106.0127)

## Gap

Baker's Proposition 2 establishes failure of positivity for
\(a>12\) at \(t=2\). The requested interval includes the eventual
positivity endpoint \(a=1\). The negative complex-node Gram form
requires analytic transfer to real nodes and then to the continuum
operator.

## Route

Write \(D_a=1+(x-y)^2+a(x^2+y^2)^2\). For \(0<a\le1\),
\(F_\pm=(\sqrt a x\pm1/2)^2+(\sqrt a y\pm1/2)^2+1/2\)
satisfy \(F_+F_-=aD_a+1-a\). Reciprocal sums, Schur products and
the convergent geometric series give Gram positivity, including
\(a=1\). A reproducing-kernel Hilbert space gives the positive
integral realization.

For \(a>1\), the real part of \(D_a(z,\bar w)\) is bounded below by
\(1-1/a-6p-8ap^2\), where \(p=(\Re z)^2+(\Re w)^2\).
This ensures a pole-free product of thin strips. The imaginary nodes
\(0,is\), with \(s^2=3/(2a)\), have Gram determinant with negative
numerator \((9-24a)/(16a^2)\) over a positive denominator.
Cauchy's formula and analytic uniqueness in the quotient by the
closed complex span of real evaluation vectors force a negative
finite real Gram form. Shrinking interval indicators give a
strictly negative quadratic form on complex Lebesgue \(L^2\).
A square-integrable row field supplies compactness and Fubini supplies
self-adjointness. Compact spectral theory yields a negative real
eigenvalue and nonzero eigenvector.

## Falsifier

A negative eigenvalue at \(0<a\le1\), or absence of a negative
eigenvalue at \(a>1\), contradicts the classification. An error in
the normalization, pole-free bound or integral realization would
invalidate the corresponding route.

## Evidence

The finite real Gram witness and the normalized integral operator
are stated in the two Baker Lean modules under
`D5/S3/HilbertOperators/`. The operator's `claim` quantifies
every real \(a>0\), every complex Lebesgue \(L^2\) input and every
real row coordinate for integrability. It specifies integral action
almost everywhere, compactness, self-adjointness and uniqueness
among bounded complex-linear realizations.

The Library note `baker2014anisotropic` binds arXiv v2 and
the related journal DOI. Springer’s metadata lists the journal
article in *Positivity* 20 (2016), 81–98.
[Author version](https://arxiv.org/pdf/1311.7094v2) ·
[Journal record](https://doi.org/10.1007/s11117-015-0342-8)

## Triage

### What the settlement shows

- PROVED by `D5/S3/HilbertOperators/BakerQuarticThreshold.result`.
  For every real \(a>0\) at \(t=2\), the unique bounded realization
  is compact and self-adjoint, is positive semidefinite iff
  \(a\le1\), and has a real strictly negative eigenvalue with a
  nonzero eigenvector iff \(a>1\). The answer to §4.4 is no on
  \((0,1]\) and yes on \((1,12]\). The earlier range \(a>12\)
  is included in this exact classification.
- PROVED by `D5/S3/HilbertOperators/BakerQuarticGramNegativity.exists_negative_gram`.
  Above one the normalized kernel admits a strictly negative finite
  real Gram form. Its existential data supply the operator's strict
  negative quadratic form.
- OPEN. Thresholds for other exponents, optimal finite real witness
  size above one, and quantitative negative-eigenvalue asymptotics
  are outside the proved statement.

## ASSUMED-UNVERIFIED

Literature checks recorded in #40353 found no exact threshold in
the searched scope of source, related papers, citation indexes
and repository catalog. The journal full text and publication
priority remain unverified. The mathematical locators are those
of arXiv v2.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/40353)
