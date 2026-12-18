---
slug: ciolan-2021-cyclotomic-exponent-zero-blocks
bibkey: ciolan2021cyclotomicexponents
doi: 10.48550/arXiv.2101.08826
url: https://arxiv.org/abs/2101.08826v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Witt/PrimitiveEulerLedger.unique_primitive_euler_ledger
  - D5/S3/Analytic/GoldenTomography/FiniteVandermondeTomography.finite_moment_readout_injective
---

# Ciolan et al. Question 7.9 on sufficient conditions for cyclotomicity

## Problem

> Is there a weaker condition than the cyclotomic exponent sequence having finite
> support that would ensure that $P_S$ is a product of cyclotomic polynomials?

Let $S\subseteq\mathbb N$ be a cofinite additive submonoid and
$P_S=(1-x)\sum_{s\in S}x^s$. Write its unique positive-index Euler exponents as
$P_S=\prod_{j\ge1}(1-x^j)^{e_j}$ in $\mathbb Z[[x]]$. Equation (2) is
coefficientwise. Proposition 2.4 identifies finite support with a finite
product of cyclotomic polynomials. The proposed infinite-zero condition has
a separate dossier.
[Question 7.9, p. 24](https://arxiv.org/pdf/2101.08826v1#page=24) · [Proposition 2.4, pp. 4–5](https://arxiv.org/pdf/2101.08826v1#page=4) · [Infinite-zero suggestion](ciolan-2021-cyclotomic-exponents-infinite-zeros.md)

## Motivation

An arbitrarily late block of length depending only on the polynomial degree
tests a fixed number of adjacent exponents at a time. The frozen Euler-ledger
theorem supplies the coefficientwise exponent sequence with opposite sign
and index shifted down by one. The frozen Vandermonde injectivity theorem
recovers the distinct inverse-root modes from consecutive moments.

## Gap

For $d=\deg P_S$, require $\forall B\ \exists N\ge\max(1,B)\ \forall i<d$,
$e_{N+i}=0$. Show that it forces an actual cyclotomic product with positive
multiplicities. Finite support implies the displayed block condition for
every finite block length. On arbitrary sequences the block condition is
strictly weaker for any fixed positive $d$, as shown by repeating one
nonzero entry and $d$ zeros. On the semigroup polynomial domain, the
criterion and finite support define the same class.

## Route

Factor the monic reverse over $\mathbb C$. Its $r$ distinct roots $u_i$ have
positive multiplicities $m_i$ summing to $d$, so $r\le d$. The negative formal
logarithmic derivative of $P_S$ gives
$a_n=\sum_i m_i u_i^n=\sum_{j\mid n}j e_j$ for $n>0$. If the maximum
modulus $R$ exceeds one, Möbius inversion at a zero exponent bounds
$|a_n|$ by $ndR^{n/2}$ because the sum contains only proper divisors.
Use the first $r$ exponents of each late degree-length block. Normalize the
corresponding moments by $R^N$ and apply the inverse Vandermonde map to the
$r$ readings. The normalized mode coefficients would tend to zero,
contradicting the constant positive norm of a maximal mode. Hence
$|a_n|\le d$, with $d$ counting multiplicities.

The bounded-Dold argument of Byszewski–Graff–Ward, Lemma 2.8, credited to
Babenko and Bogatyĭ, gives finite support. The divisor pair bound
$\tau(n)\le2\sqrt n$ gives the explicit cutoff $e_n=0$ for $n>4d^2$.
With finite support, the integral Euler factor laws clear the Euler denominators in $\mathbb Z[x]$.
Every normalized irreducible factor then divides a binomial $x^j-1$
and is a cyclotomic polynomial. Evaluation at one excludes $\Phi_1$,
and the constant coefficient fixes the unit. The finite gap formula gives
constant coefficient one for every cutoff since zero belongs to $S$.
For $d=0$, $P_S=1$ and
the product is empty.
[Lemma 2.8](https://arxiv.org/pdf/2007.04031v4#page=8) · [Proposition 2.4](https://arxiv.org/pdf/2101.08826v1#page=4)

## Falsifier

An eligible semigroup polynomial with the specified late blocks and an
exponent $e_n\ne0$ for $n>4d^2$, or with those blocks and no finite
cyclotomic factorization, would refute the corresponding conclusion.

## Evidence

The Lean proof works for the finite-gap polynomial of any additive
submonoid and cutoff, given its coefficientwise Euler representation.
For a cofinite submonoid, choosing a conductor bound identifies the finite-gap
polynomial with $P_S$. The conclusion is equality in $\mathbb Z[x]$ to a finite product of positive
powers of positive-index cyclotomic polynomials.
[Mode estimate and cutoff](../Blueprint/D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.md) · [Integral Euler factor laws](../Blueprint/D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.md) · [Lean endpoint](../D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.lean) · [Preregistration #45235](https://github.com/the-omega-institute/trureturing/issues/45235)

## Triage

Theorem. The length depends on the degree of the same polynomial.

## ASSUMED-UNVERIFIED

Priority for the precise degree-length criterion remains open. The survey
establishes the bounded-sequence step and attributes it to Babenko and
Bogatyĭ. The original full text and the scope of any equivalent prior
zero-block theorem remain unverified.
[Survey](https://arxiv.org/pdf/2007.04031v4#page=8) · [Original paper](https://doi.org/10.1070/IM1992v038n01ABEH002185)
