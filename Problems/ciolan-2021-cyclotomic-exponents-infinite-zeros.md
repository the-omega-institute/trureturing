---
slug: ciolan-2021-cyclotomic-exponents-infinite-zeros
bibkey: ciolan2021cyclotomicexponents
doi: 10.48550/arXiv.2101.08826
url: https://arxiv.org/abs/2101.08826v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Witt/PrimitiveEulerLedger.unique_primitive_euler_ledger
---

# Ciolan et al.'s infinite-zero suggestion after Question 7.9

## Problem

> A possible way to weaken the condition would be, for instance, to require that the exponent
> sequence has infinitely many zeros.

The resulting universal implication says that for every cofinite additive
submonoid of $\mathbb N$, infinitely many positive indices of zero
cyclotomic exponent force a finite cyclotomic-polynomial factorization.
The exponent sequence is the unique representation of equation (2).
[Question 7.9 and following paragraph, p. 24](https://arxiv.org/pdf/2101.08826v1#page=24)

## Motivation

The suggestion concerns sparse support. The residue decomposition of
$\langle 3,4k,5k\rangle$ concentrates the Euler exponents in one
congruence class beyond the degree-three correction.

## Gap

Produce one cofinite additive submonoid with infinitely many zero exponents
and a noncyclotomic polynomial. Retain all parameters $k\ge2$ coprime to
$3$ and arbitrarily late zero runs of a prescribed fixed length.

## Route

Put $T=\langle3,4,5\rangle$ and $S_k=\langle3,4k,5k\rangle$.
The classes $3a+kT$ for $0\le a<k$ are disjoint and fill $S_k$.
Every $n\ge6k$ belongs to $S_k$. Using $P_T=1-x+x^3$ gives
$$
(1-x^3)(1-x^k)P_{S_k}
  =(1-x)(1-x^{3k})(1-x^k+x^{3k}).
$$
The proof uses the integral Euler factor laws for products and substitution $x\mapsto x^k$.
The only terms outside multiples of $k$ in $e_j(S_k)$ occur at the
correction indices 1 and 3. More precisely for all $j>0$,
$$
e_j(S_k)=\mathbf 1_{j=1}+\mathbf 1_{j=3k}-\mathbf 1_{j=3}
 -\mathbf 1_{j=k}+\mathbf 1_{k\mid j}\,e_{j/k}(T).
$$
The cubic $1-y+y^3$ has a real zero in $(-2,-1)$. For any complex
$k$th root of that zero, the binomial factors on the left of the
polynomial identity are nonzero and the polynomial vanishes. Such a
root has modulus greater than one. All cyclotomic roots have modulus one.
For $k=2$ every odd exponent from index five vanishes.

For each prescribed $L\in\mathbb N$, take $k=1+3(L+1)$. This one
noncyclotomic semigroup has a run of $L$ consecutive zero exponents
beyond every bound. The family theorem gives $k-1$ consecutive zeros
after any sufficiently large multiple of $k$. Zero exponents therefore
have lower density at least $1-1/k$. The separate sufficient condition
uses the polynomial's degree as its run length.
[Degree-length criterion](ciolan-2021-cyclotomic-exponent-zero-blocks.md)

## Falsifier

A cyclotomic factorization for an eligible $S_k$, or a nonzero
$e_j(S_k)$ at $j>3$ with $k\nmid j$, would falsify the respective
counterexample claim.

## Evidence

The closed Lean negation uses the witness $S_2=\langle3,8,10\rangle$.
The same owner gives the full family, its exponent identity and the
quantifier order $\forall L\ \exists k\ \forall B\ \exists N>B$.
[Integral Euler factor laws](../Blueprint/D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.md) · [Lean endpoint](../D5/S3/Arith/NumericalSemigroups/CiolanInfiniteZeros.lean) · [Preregistration #45235](https://github.com/the-omega-institute/trureturing/issues/45235)

## Triage

Theorem. The witness refutes the specific infinite-zero implication.

## ASSUMED-UNVERIFIED

The preregistered paper and repository searches found no matching refutation
in their inspected scope. Publication priority remains unverified.
