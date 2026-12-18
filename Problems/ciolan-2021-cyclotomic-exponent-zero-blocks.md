---
slug: ciolan-2021-cyclotomic-exponent-zero-blocks
bibkey: ciolan2021cyclotomicexponents
doi: 10.48550/arXiv.2101.08826
url: https://arxiv.org/abs/2101.08826v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.cyclotomic_of_distinct_inverse_root_blocks
  - D5/S1/Recurrence/Witt/PrimitiveEulerLedger.unique_primitive_euler_ledger
  - D5/S3/Analytic/GoldenTomography/FiniteVandermondeTomography.finite_moment_readout_injective
---

# The distinct inverse-root zero-block criterion for cyclotomicity

## Problem

The criterion registered in #45235 concerns the finite-gap polynomial of an
additive submonoid $S\subseteq\mathbb N$ at any cutoff $C\in\mathbb N$,
$p=1+(x-1)\sum_{n<C,\ n\notin S}x^n$. Assume that its Euler exponents
$(e_j)_{j\ge1}$ represent $p$ coefficientwise as
$p=\prod_{j\ge1}(1-x^j)^{e_j}$ in $\mathbb Z[[x]]$.
Let $r$ be the number of distinct complex roots of the reverse of $p$,
equivalently the number of distinct inverse roots of $p$. If for every
$B\in\mathbb N$ there is an $N\ge\max(1,B)$ with $e_{N+i}=0$ for every
$i<r$, then $p$ is a finite product in $\mathbb Z[x]$ of cyclotomic
polynomials with positive integral multiplicities, allowing the empty product.

For a cofinite $S$ and a conductor bound $C$, this is the criterion for
$P_S=(1-x)\sum_{s\in S}x^s$.
[Preregistration #45235](https://github.com/the-omega-institute/trureturing/issues/45235)

## Motivation

Ciolan et al., Question 7.9, asks a broader question.

> Is there a weaker condition than the cyclotomic exponent sequence having finite
> support that would ensure that $P_S$ is a product of cyclotomic polynomials?

The distinct inverse-root and degree-length criteria leave Question 7.9
open. On numerical semigroups, both criteria are equivalent to finite
exponent support. The paper's infinite-zero suggestion has a separate dossier.
[Question 7.9, p. 24](https://arxiv.org/pdf/2101.08826v1#page=24) · [Proposition 2.4, pp. 4–5](https://arxiv.org/pdf/2101.08826v1#page=4) · [Infinite-zero suggestion](ciolan-2021-cyclotomic-exponents-infinite-zeros.md)

A window sized by the number of distinct inverse roots tests a fixed number
of adjacent exponents at a time. The frozen Euler-ledger
theorem supplies the coefficientwise exponent sequence with opposite sign
and index shifted down by one. The frozen Vandermonde injectivity theorem
recovers the distinct inverse-root modes from consecutive moments.

## Gap

The local zero blocks must control all sufficiently large Euler indices
before a finite cyclotomic factorization can be obtained. Finite support
gives late blocks of every fixed length. For each fixed positive length,
repeatedly alternating a nonzero entry and a zero block of that length gives
an arbitrary sequence with late blocks and infinite support. The implication
from late blocks to finite support uses the polynomial's Euler representation.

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

The theorem `cyclotomic_of_distinct_inverse_root_blocks` proves the stated
finite-gap criterion. For a cofinite submonoid, `coe_semigroupPolynomial`
identifies the gap polynomial at a conductor bound with $P_S$.

The degree-length theorem `cyclotomic_of_late_zero_blocks` is a corollary.
Since $r\le d=\deg p$, each late block of length $d$ contains a block of
length $r$ at the same start. Lean also proves the degree-length criterion
equivalent to a zero tail in the represented ledger. The separate implication
from cyclotomic factorization to finite exponent support for numerical
semigroups comes from Ciolan et al., Proposition 2.4.
[Proposition 2.4, pp. 4–5](https://arxiv.org/pdf/2101.08826v1#page=4)
[Mode estimate and cutoff](../Blueprint/D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks.md) · [Integral Euler factor laws](../Blueprint/D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.md) · [Lean endpoint](../D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks.lean)

## Triage

Theorem. The window length depends on the distinct inverse roots of the same polynomial.

## ASSUMED-UNVERIFIED

Priority for the degree-length and distinct inverse-root late-window criteria
remains open. The survey establishes the bounded-sequence step and attributes
it to Babenko and Bogatyĭ. The original full text and the scope of any equivalent prior
zero-block theorem remain unverified.
[Survey](https://arxiv.org/pdf/2007.04031v4#page=8) · [Original paper](https://doi.org/10.1070/IM1992v038n01ABEH002185)
