---
bibkey: dimitrov2026c2
authors: S. I. Dimitrov
year: 2026
title: "Lower bounds on expressions depending on the functions φ(n), ψ(n) and σ(n), III"
doi: null
url: https://arxiv.org/abs/2606.12484v1
claim: "Conjecture 2 asserts a reciprocal-product lower bound for the kth powers of the entire pair sums phi+psi, phi+sigma and psi+sigma, for every integer n ≥ 2 and k ≥ 1."
strata_touched:
  - D5/S3/Arith/Divisors/DimitrovPairSumC2
license: source-reference
triage: anchor
---

# The powered pair-sum reciprocal-product bound

## Verified locator

[arXiv abstract](https://arxiv.org/abs/2606.12484v1).
[Part III, §2, Conjecture 2](https://arxiv.org/html/2606.12484v1#Thmconjecture2).

Let $x=\varphi(n)+\psi(n)$, $y=\varphi(n)+\sigma(n)$,
$z=\psi(n)+\sigma(n)$. The full claim is

\[
(x^k+y^k+z^k)\left(\frac1{x^k}+\frac1{y^k}+\frac1{z^k}\right)
\ge
\frac{5n^k(n+1)^k+2(n+1)^{2k}+2n^{2k}}{n^k(n+1)^k}.
\]

The integers satisfy $n\ge2$ and $k\ge1$, so the Lean binders are natural
numbers. The three functions are Euler's totient, Dedekind's product
$\psi(n)=\prod_{p^e\parallel n}p^{e-1}(p+1)$, and the positive-divisor
sum $\sigma(n)=\sum_{d\mid n}d$. Function values and $n$ are cast to the reals
before powers and divisions.

## Consumed Lean suppliers

Totient positivity and the arithmetic bounds
`DimitrovLowerBoundsC4C5.psi_ge` and `sigma_ge_psi` give positivity and $x\le y$.
By the first projection of `DimitrovPsiSigmaSeparation.separation`,
$q=(n+1)/n$ satisfies $q\le z/y$.
With $X=x^k$, $Y=y^k$ and $Z=z^k$, positivity and $q\ge1$ give
$0<X\le Y\le Z$ and $q^k\le Z/Y$.
The ordered reciprocal bound applies to $Z^{-1},Y^{-1},X^{-1}$
with threshold $q^k$, using $Y^{-1}/Z^{-1}=Z/Y$.
The reciprocal product is invariant under inversion and permutation.
The resulting bound $5+2(q^k+1/q^k)$ is the displayed right side
by clearing positive denominators.

The analytic step directly uses
`DimitrovLowerBoundsC4C5.ordered_reciprocal_bound`, the ordered specialization
of Michael Mazur's pinned `FrontierMathLean.three_term_ratio_inequality`
in the existing modified Apache-2.0 source port.
The original declarations, immutable URLs, source hashes, attribution
including the disclosed Codex contribution, and receiver-pin retirement
condition are recorded in the [C4/C5 source note](dimitrov2026c4c5.md#lean-analytic-supplier)
and the [direct supplier note](mazur2026reciprocal.md).
The full [Apache-2.0 license](../../docs/reports/licenses/dimitrov-LICENSE.txt)
accompanies that port.
