---
slug: dimitrov-2606-12484-conjecture-2
bibkey: dimitrov2026c2
doi: null
url: https://arxiv.org/abs/2606.12484v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Divisors/DimitrovPairSumC2.result
---

# Dimitrov's Conjecture 2

## Problem

For every pair of integers $n\ge 2$ and $k\ge 1$, set
$x=\varphi(n)+\psi(n)$, $y=\varphi(n)+\sigma(n)$ and
$z=\psi(n)+\sigma(n)$. Dimitrov's conjecture is the real inequality

$$
(x^k+y^k+z^k)\left(\frac{1}{x^k}+\frac{1}{y^k}+\frac{1}{z^k}\right)
\ge
\frac{5n^k(n+1)^k+2(n+1)^{2k}+2n^{2k}}{n^k(n+1)^k}.
$$

Here $\varphi$ is Euler's totient, $\psi(n)=\prod_{p^e\parallel n}p^{e-1}(p+1)$
is Dedekind's function, and $\sigma(n)=\sum_{d\mid n}d$ sums positive
divisors. Each power on the left applies to an entire pair sum.
[arXiv:2606.12484v1, §2, Conjecture 2](https://arxiv.org/html/2606.12484v1#Thmconjecture2).

## Motivation

Theorem 2 of the source gives the case $k=1$. The conjecture extends the
same reciprocal-product bound to every positive integer exponent. The
Lean proposition `DimitrovPairSumC2.claim` uses natural-number binders
with the two original lower bounds and casts the function values and
$n$ to the reals before the indicated arithmetic.
[Source note](../Library/ArithUnits/dimitrov2026c2.md).

## Gap

The literature screen in #36149 found the generic analytic supplier in
the pinned Mazur development and a different cubic quotient involving
the same pair sums in Dimitrov–Lazarova Part 4. The screen found no prior
settlement of the displayed full inequality.
[#36149](https://github.com/the-omega-institute/trureturing/issues/36149).

## Route

Totient positivity and the arithmetic bounds give $0<x\le y$ and $z>0$.
The first projection of `DimitrovPsiSigmaSeparation.separation` gives
$q\le z/y$ for $q=(n+1)/n\ge1$. Set $X=x^k$, $Y=y^k$ and $Z=z^k$.
Power monotonicity gives $0<X\le Y\le Z$ and $q^k\le Z/Y$. The ordered
reciprocal-product bound applies to $Z^{-1},Y^{-1},X^{-1}$, since
$Y^{-1}/Z^{-1}=Z/Y$. Inversion and reordering preserve the product of the
sum and the reciprocal sum. Applying the port of
`FrontierMathLean.paper_bound_eq_normalized` with $u=n$ and $v=n+1$
converts $5+2(q^k+q^{-k})$ to the displayed bound.
[Analytic supplier and attribution](../Library/ArithUnits/mazur2026reciprocal.md).

## Falsifier

An exact pair $(n,k)$ in the stated ranges with the real left-hand side
strictly below the displayed fraction would refute the conjecture.

## Evidence

The Lean theorem `DimitrovPairSumC2.result` proves `claim`. Its Reg
mirror binds the two bounded parameters and the real inequality through
source equivalence. The typed Scribe attaches the proved resolution to
`result`.
[Lean](../D5/S3/Arith/Divisors/DimitrovPairSumC2.lean) ·
[Reg](../Reg/D5/S3/Arith/Divisors/DimitrovPairSumC2.lean) ·
[Blueprint](../Blueprint/D5/S3/Arith/Divisors/DimitrovPairSumC2.md).

## Triage

**Proved in Lean.** The result covers every $n\ge2$ and every $k\ge1$.

## ASSUMED-UNVERIFIED

The arXiv history, pinned public donor, adjacent papers and catalog
search have bounded coverage. Publication priority remains unverified.
