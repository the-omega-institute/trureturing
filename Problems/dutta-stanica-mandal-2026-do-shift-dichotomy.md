---
slug: dutta-stanica-mandal-2026-do-shift-dichotomy
bibkey: duttastanicamandal2026perturbations
doi: null
url: https://arxiv.org/abs/2602.21632v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.result
---

# Dutta–Stănică–Mandal Dembowski–Ostrom shift dichotomy

## Problem

Ranit Dutta, Pantelimon Stănică and Bimal Mandal ask in Problem 3.15(2),
on printed page 13 of arXiv:2602.21632v1:

> Can this dichotomy be extended to other classes of functions that share structural properties with monomials, such as Dembowski–Ostrom polynomials or other homogeneous-like structures?

For every $n>0$, take a field $K$ of characteristic two and order
$2^n$, and a polynomial $F(x)=\sum_{0\le i<j<n}a_{ij}x^{2^i+2^j}$
with $a_{ij}\in K$ and bijective evaluation on $K$. This is the strict
form of Equation (6), with only the indicated pairs and no added linear
or constant term. For each fixed $c\in K\setminus\{0,1\}$, the proposed
dichotomy says that $G_a(x)=F(x+a)-cF(x)$ is bijective for every nonzero
$a$ in $K$, or fails to be bijective for every nonzero $a$.
[Problem 3.15(2)](https://arxiv.org/pdf/2602.21632v1#page=13)
[Equation (6)](https://arxiv.org/pdf/2602.21632v1#page=16)

## Motivation

Theorem 3.8 uses homogeneity to relate the shift maps of a monomial
permutation by invertible input and output scalings. For a monomial of
degree $d$ and $\lambda\ne0$, the identity is
$G_{\lambda a}(x)=\lambda^d G_a(\lambda^{-1}x)$.
Equation (6) permits several degrees within a single permutation, and
Theorem 3.25 treats perfect $c$-nonlinearity for this strict class.
[Theorem 3.8](https://arxiv.org/pdf/2602.21632v1#page=10)
[Theorem 3.25](https://arxiv.org/pdf/2602.21632v1#page=18)

The frozen theorem `CalderiniOddSpectrum.result` gives exact
multiplicities for the ordinary binary difference fibers of
$x\mapsto x^{-1}+x^5$ over fields of order $2^m$ for odd $m\ge3$.
It supplies related motivation through difference distributions.

## Gap

The authors' $\mathbb F_{32}$ example $x^3+x^5$ already has mixed
shift behavior, as reported after Theorem 3.8 and in Remark 3.14.
Its evaluation identifies 0 and 1. To refute the unrestricted extension
of the permutation dichotomy, one needs a bijective $F$ of the strict
binary form with two nonzero shifts of opposite behavior at the same
allowed scalar.
[Example discussion](https://arxiv.org/pdf/2602.21632v1#page=11)
[Remark 3.14](https://arxiv.org/pdf/2602.21632v1#page=13)

## Route

Take $K=\mathbb F_2[T]/(T^6+T+1)$, let $\theta$ be the residue of $T$,
and set $c=\theta$. The modulus is irreducible and the power basis gives
$|K|=64$. Set $F(x)=x^3+(\theta+1)x^{10}+\theta^3x^{17}$. Its nonzero
coefficients belong to the pairs $(0,1)$, $(1,3)$, and $(0,4)$ in
Equation (6).

Decode each six-bit integer as coefficients on $1,\theta,\ldots,\theta^5$.
The decoder is bijective and sends XOR to addition and reduced polynomial
multiplication to field multiplication. Both $F$ and $G_{\theta^3+\theta}$
have 64 distinct output codes. For $G_1$, input codes 6 and 8 both give
output code 52. The collision excludes the all-bijective disjunct and the
bijection at $\theta^3+\theta$ excludes the all-nonbijective disjunct.

## Evidence

- Preregistration. [Issue #44239](https://github.com/the-omega-institute/trureturing/issues/44239)
- Lean source `D5/S3/Arith/FiniteFields/DuttaStanicaMandalDOShiftRefutation.claim`
  and draft theorem `D5/S3/Arith/FiniteFields/DuttaStanicaMandalDOShiftRefutation.result`
  with source type `¬ claim`. Elaboration, kernel acceptance and the axiom
  closure are unverified.
- Independent finite arithmetic also gives a collision at shift code 11,
  with inputs 1 and 22 both mapping to code 25. Bad shift codes 1 and 11
  sum to the good shift code 10. This refutes the subspace assertion in
  Proposition 3.11 and Theorem 3.12 for this example at the arithmetic level.
  [Proposition 3.11](https://arxiv.org/pdf/2602.21632v1#page=11)
  [Theorem 3.12](https://arxiv.org/pdf/2602.21632v1#page=12)

## Falsifier

A discrepancy in irreducibility, the field order, the coefficient-pair
shape, either bijection, or the distinct-input collision would invalidate
this witness.

## Triage

`theorem`.

### Scope

The draft theorem targets the universal extension to strict binary
Dembowski–Ostrom permutations in Problem 3.15(2). Theorem 3.8 covers
monomial permutations under its homogeneity hypothesis. The characterization
in Problem 3.15(1) and extensions to other homogeneous-like classes are
separate questions. The subspace observation has finite arithmetic evidence
and lies outside the statement of the Lean endpoint.

## ASSUMED-UNVERIFIED

The source attributions use arXiv v1. Later revisions and publication
priority are unverified.
