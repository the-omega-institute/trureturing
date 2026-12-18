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

A window sized by the number of distinct inverse roots tests a fixed number
of adjacent exponents at a time. The frozen Euler-ledger
theorem supplies the coefficientwise exponent sequence with opposite sign
and index shifted down by one. The frozen Vandermonde injectivity theorem
recovers the distinct inverse-root modes from consecutive moments.

## Gap

For $d=\deg P_S$ and $r$ the number of distinct complex inverse roots, require
$\forall B\ \exists N\ge\max(1,B)\ \forall i<r$, $e_{N+i}=0$.
Show that it forces an actual cyclotomic product with positive multiplicities.
The registered degree-length criterion follows from $r\le d$ by truncating
each block. Finite support gives late blocks of every fixed length. For each
fixed positive length, repeatedly alternating a nonzero entry and a block of
that length gives an arbitrary sequence with late blocks and infinite support.
On the semigroup polynomial domain, the block criterion and finite support
define the same class.

## Route

Factor the monic reverse over $\mathbb C$. Its $r$ distinct roots $u_i$ have
positive multiplicities $m_i$ summing to $d$. The negative formal logarithmic
derivative gives $a_n=\sum_i m_i u_i^n=\sum_{j\mid n}j e_j$ for $n>0$.
This is the Möbius-inverted form of Ciolan et al., Lemma 3.5, equation (16),
which applies to integral polynomials with constant coefficient one.
[Lemma 3.5, equation (16), p. 10](https://arxiv.org/pdf/2101.08826v1#page=10)

If the maximum modulus $R$ exceeds one, Möbius inversion at a zero exponent
bounds $|a_n|$ by $ndR^{n/2}$ because the sum contains only proper divisors.
Normalize the $r$ moments in each late block by $R^N$ and apply the inverse
Vandermonde map. The normalized mode coefficients would tend to zero,
contradicting the constant positive norm of a maximal mode. Hence
$|a_n|\le d$, with $d$ counting multiplicities.

The bounded-Dold argument of Byszewski–Graff–Ward, Lemma 2.8, credited to
Babenko and Bogatyĭ, gives finite support. Here the Möbius sum gives
$n|e_n|\le d\tau(n)$, where
$\tau(n)$ counts the positive divisors. Integrality gives $e_n=0$ whenever
$d\tau(n)<n$, including prime $n>2d$. The divisor-pair bound
$\tau(n)\le 2\sqrt n$ gives $e_n=0$ for $n>4d^2$.
[Lemma 2.8](https://arxiv.org/pdf/2007.04031v4#page=8)

If the ledger vanishes from entry $N$, denominator clearing uses only
binomials $x^{i+1}-1$ with $i<N$. Each normalized irreducible factor is then
cyclotomic at some index dividing $i+1$. Evaluation at one excludes
$\Phi_1$, so the factor indices obey $1<j\le N$. The representation
gives constant coefficient one, which fixes the unit.
The arbitrary-cutoff gap formula has constant coefficient one because zero
belongs to the submonoid. When $d=0$, $P_S=1$ and the product is empty.
[Proposition 2.4, pp. 4–5](https://arxiv.org/pdf/2101.08826v1#page=4)

## Falsifier

An eligible polynomial with the specified late blocks and $e_n\ne0$ at an
index with $d\tau(n)<n$, or an eligible finite-gap polynomial with those blocks
and no finite cyclotomic factorization, would refute the corresponding conclusion.

## Evidence

The Lean proof works for the finite-gap polynomial of any additive
submonoid and cutoff, given its coefficientwise Euler representation.
For a cofinite submonoid, choosing a conductor bound and using
`coe_semigroupPolynomial` identifies the finite-gap polynomial with $P_S$.
Both endpoints conclude equality in $\mathbb Z[x]$ to a finite product
of positive integral powers of cyclotomic polynomials. Lean also proves
the degree-length criterion equivalent to a zero tail in the represented ledger. For numerical semigroups, the
reverse implication from cyclotomic factorization to finite exponent support
is the reverse direction of Ciolan et al., Proposition 2.4.
[Proposition 2.4, pp. 4–5](https://arxiv.org/pdf/2101.08826v1#page=4)
[Mode estimate and cutoff](../Blueprint/D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.md) · [Integral Euler factor laws](../Blueprint/D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.md) · [Lean endpoint](../D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.lean) · [Preregistration #45235](https://github.com/the-omega-institute/trureturing/issues/45235)

## Triage

Theorem. The window length depends on the distinct inverse roots of the same polynomial.

## ASSUMED-UNVERIFIED

Priority for the degree-length and distinct inverse-root late-window criteria
remains open. The survey establishes the bounded-sequence step and attributes
it to Babenko and Bogatyĭ. The original full text and the scope of any equivalent prior
zero-block theorem remain unverified.
[Survey](https://arxiv.org/pdf/2007.04031v4#page=8) · [Original paper](https://doi.org/10.1070/IM1992v038n01ABEH002185)
