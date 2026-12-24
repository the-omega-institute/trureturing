---
slug: ripa-di-pietro-squarefree-tetration-inequality
bibkey: ripa2026tetration
doi: 10.7546/nntdm.2026.32.3.477-496
url: https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf
triage: theorem
motivation_gids:
  - D5/S3/Arith/PrimeFactorization.exists_prime_factorization
---

## Problem

Issue #24512 states the following.

> For every integer radix $r>1$ that is squarefree and composite, and every integer $a>1$ with $r\nmid a$, write $a=\prod_{i=1}^{\omega(a)}p_i^{\eta_i}$, with distinct primes $p_i$ and positive integers $\eta_i$. The eventual speeds of $a$ and each $p_i$ must exist, and the assertion is
>
> $$
> v_{\bar b}^{[r]}(a)\ \ge\ \min_{1\le i\le\omega(a)}v_{\bar b}^{[r]}(p_i).
> $$
>
> There is **no coprimality assumption** on $a$ and $r$. Only the composite squarefree branch is nominated; neither the nonsquarefree infinitude assertion nor the full Conjecture 3.1 is the target.

The last line of Appendix B, equation (3.4), reads “$\ge \min\{v_{\bar b}^{[r]}(p_i):i=1,2,\ldots,\omega(a)\}$ if $r\in(S\setminus P)$,” with $v_{\bar b}^{[r]}(a)$ on the left. The surrounding hypothesis $\operatorname{rad}(r)\nmid a$ is $r\nmid a$ on this branch. [Issue #24512](https://github.com/the-omega-institute/trureturing/issues/24512) · [Journal, pp. 493–494](https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf)

## Motivation

The minimum in (3.4) uses distinct primes of the base. Prime factorization connects their local congruences to the congruence of the base, including the multiplicity of each prime in the product. [Prime factorization](../D5/S3/Arith/PrimeFactorization.lean)

## Gap

The journal identifies the composite squarefree inequality as genuinely conjectural. Ripà’s follow-up proves the stabilization and local increment ingredients and explicitly leaves the separate composite squarefree multiplicative inequality outside its scope. In a mixed base, primes dividing the base contribute valuations to the radix order at each height. Showing that these primes eventually leave the minimum is necessary to use the remaining local slopes in the product argument. [Journal](https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf) · [Follow-up v1](https://arxiv.org/pdf/2611.10018v1)

## Route

Put $T_0=1$, $T_{h+1}=a^{T_h}$ and $D_h=T_{h+1}-T_h>0$. At each prime $q\mid r$ with $q\nmid a$, lifting the exponent gives the eventual local increment $c_q(a)=\nu_q(a^{q-1}-1)$ for odd $q$, and $c_2(a)=\nu_2(a^2-1)-1$ for $q=2$. The odd case uses stabilization modulo $q-1$. For $q\mid a$, the valuation of $D_{h+1}$ is $T_h\nu_q(a)$, which eventually exceeds every affine bound in $h$.

The order of $D_h$ to a squarefree radix is the smallest of its prime valuations. A nondividing radix prime exists by $r\nmid a$. The eventual slope of the finite minimum is the smallest slope among the unit-prime tails, using the least intercept among ties. The order difference at source height $b$ uses $D_{b-1}$ and $D_b$. This gives an exact positive-height speed for $a$ and each of its distinct prime divisors, since a composite radix cannot divide a prime.

Let $k$ be the smallest prime-factor speed. At a unit radix prime $q$ minimizing the base’s increment, all prime factors of $a$ are units and each has local increment at least $k$. For $k>0$ this gives congruence to one for their local powers modulo $q^{k+[q=2]}$. Raising to their multiplicities and multiplying gives the same congruence for $a$, so its local increment is at least $k$. For $k=0$ the bound holds by nonnegativity.

## Falsifier

An admissible pair with no eventual speed for the base or one of its prime divisors, or with certified speeds reversing the inequality, would refute the claim. For the local recurrence, $a=2$ and $q=7$ give $D_1=2$ and $D_2=12$, both of order zero at $7$, while $c_7(2)=1$. These values rule out replacing the eventual odd-prime increment by an all-height recurrence.

## Evidence

The frozen Lean theorem `result : claim` proves existence of the source speeds and the inequality for every source-compatible assignment. Its recorded axiom closure is `Classical.choice`, `Quot.sound`, and `propext`. [Lean source](../D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.lean) · [Frozen state](../Golden/Frozen/state/D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.lean.json)

The Reg source-equivalence binding is `declared_validated` for the natural-valued readout `w p`, the speed of the prime divisor attaining the minimum and the left operand of the final bound `w p ≤ v`. [Reg source](../Reg/D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.lean)

## Triage

The composite squarefree branch is resolved for every $a>1$ with $r\nmid a$, including bases that share prime factors with $r$.

## ASSUMED-UNVERIFIED

Publication priority remains unverified.
