---
bibkey: nhan2026infinitelowertriangular
authors: Pham The Nhan
year: 2026
title: "Infinite lower triangular matrices that are similar to their inverses but are not products of two involutions"
doi: 10.48550/arxiv.2611.31887
url: https://arxiv.org/abs/2611.31887v1
claim: "The paragraph after Theorem A leaves open the two small-field cases of lower unitriangular conjugacy to the inverse without factorization into two involutions."
strata_touched:
  - D5/S3/ArithUnits/SmallFieldTriangularReversibility
license: citation-only
triage: anchor
---

# Infinite lower triangular matrices and products of involutions

## Verified locator

- DOI: https://doi.org/10.48550/arxiv.2611.31887
- URL: https://arxiv.org/abs/2611.31887v1

Pham The Nhan, arXiv:2611.31887v1, printed p. 2, paragraph immediately following Theorem A. The versioned PDF has SHA-256 `84e39b0c2d895409e641c5bf8ba4f47f3da3a8ceda682afa9370c669f7f9dbb6`.
[Versioned PDF](https://arxiv.org/pdf/2611.31887v1#page=2) · [DataCite record](https://api.datacite.org/dois/10.48550/arxiv.2611.31887)

## Source question

The paragraph immediately following Theorem A says that the theorem “applies over every field with at least four elements, including all algebraically closed fields, but leaves the cases F₂ and F₃ open.”

The existence question asks for a lower unitriangular automorphism and a lower triangular conjugator to its inverse. The obstruction to a product of two involutions is in the full group of column-finite matrices with column-finite inverses. Theorem A additionally obtains period four over fields of cardinality at least four. The algebraic pattern for the two by two Laurent operator is from §3.

## Four is the minimum common period

Both small fields admit a lower unitriangular automorphism
and a lower triangular reverser of common period four.
The obstruction excludes a product of two involutions in the
full group of linear automorphisms. Nhan's Theorem A gives
period four over every larger field.

In the Laurent basis \((1,t)\) with \(x=t^2\), take a matrix
with rows \((p,-xr)\) and \((r,s)\), where \(ps+xr^2=1\).
Multiplication by \(t\) reverses it. A simple zero of
\(p+s-2\) at \(x=0\) forces every linear reverser to commute
with \(x\). This follows by applying Cayley–Hamilton to
the inverse shift on a finite free module of bilateral
recurrences. Each residual irreducible factor has a
nonunit constant coefficient, as seen by specialization
at zero and by scaling at infinity.

A degree descent in the centralizer norm excludes an
involutory reverser when
\(\deg(p+s)>1+2\deg\gcd(r,s-p)\). Explicit choices over
both small fields meet that bound and preserve the
filtration associated with \(t-1\) and \(x-1\). The shift
of four places is multiplication by \((t-t^{-1})^2\).

Over any field, grouping a pair of common period at most
three into polynomial shift blocks gives module rank at
most three. On a nonscalar two-dimensional reciprocal
block the reverser has trace zero. Lower triangular
specialization makes its square a square scalar in the field.
In rank three the remaining fixed line can be treated by
an integral projector or the same scalar rescaling. The
unipotent case uses inversion on each Jordan chain.
Thus a two-involution factorization always exists at
periods one, two and three.
[Complete proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1189)
