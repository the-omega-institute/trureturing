---
bibkey: ciolan2021cyclotomicexponents
authors: Alexandru Ciolan, Pedro A. García-Sánchez, Andrés Herrera-Poyatos, and Pieter Moree
year: 2021
title: Cyclotomic exponent sequences of numerical semigroups
doi: 10.48550/arXiv.2101.08826
url: https://arxiv.org/abs/2101.08826v1
claim: "Question 7.9 asks for a weaker sufficient condition for cyclotomicity. The following paragraph suggests infinitely many zero cyclotomic exponents."
strata_touched:
  - D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial
  - D5/S3/Arith/NumericalSemigroups/CiolanInfiniteZeros
  - D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks
  - D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic
  - D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks
license: citation-only
triage: anchor
---

# Cyclotomic exponent sequences of numerical semigroups

## Verified locator

https://doi.org/10.48550/arXiv.2101.08826

The PDF for v1 has SHA-256 `666c286d3bb4eff6355014229cd17580f2d75d1585e074f1b4b516a8e9897d6d`.
[arXiv v1](https://arxiv.org/abs/2101.08826v1)

For numerical semigroups, equation (1) gives the full finite gap polynomial and equation (2) gives its unique
coefficientwise product in positive degrees. Definition 1.1 defines
cyclotomicity by finite support of the integral exponents. Proposition 2.3
uses $P_S(1)=1$ to deduce $\sum_{j\ge1} e_j=0$ for a cyclotomic numerical
semigroup. The proof of Proposition 2.4 uses this sum to cancel the collective
sign when replacing $1-x^j$ by $x^j-1$. Proposition 2.4 identifies finite
exponent support with an actual finite product of cyclotomic polynomials with
positive integer multiplicities.
[Equations (1) and (2), pp. 1–2](https://arxiv.org/pdf/2101.08826v1#page=1) · [Propositions 2.3 and 2.4, pp. 4–5](https://arxiv.org/pdf/2101.08826v1#page=4)

The finite-gap formula gives constant coefficient one and evaluation one at
$x=1$ for every additive submonoid and cutoff. The integral Euler ledger
gives a finite cyclotomic product for every represented integral polynomial
with a finite ledger tail and nonzero evaluation at one. At a conductor
cutoff these results apply to the paper’s numerical-semigroup polynomial.

Equation (8) gives the corresponding product identity for gluings. The
paper’s gluing definition excludes minimal generators, and $3$ is a
minimal generator of $T=\langle 3,4,5\rangle$. The identity for
$S_k=3\mathbb{N}+kT$ follows here from the disjoint residue decomposition
for $\gcd(k,3)=1$.
[Equation (8), p. 6](https://arxiv.org/pdf/2101.08826v1#page=6)

For an integral polynomial $f$ with constant coefficient one, let $s_f(n)$
denote the $n$th power sum of its inverse roots counted with multiplicity.
Lemma 3.5, equation (16), gives $n e_f(n)=\sum_{j\mid n}\mu(n/j)s_f(j)$
for $n>0$, citing Moree, Lemma 1. Möbius inversion gives the equivalent
identity $s_f(n)=\sum_{j\mid n} j e_f(j)$. This supplies the inverse-root
identity used in the late-window argument.
[Lemma 3.5, equation (16), p. 10](https://arxiv.org/pdf/2101.08826v1#page=10)

> Is there a weaker condition than the cyclotomic exponent sequence having finite
> support that would ensure that $P_S$ is a product of cyclotomic polynomials?

The next paragraph suggests requiring infinitely many zeros. The source uses
cofinite additive submonoids of the nonnegative integers throughout.
[Question 7.9 and following paragraph, p. 24](https://arxiv.org/pdf/2101.08826v1#page=24)
