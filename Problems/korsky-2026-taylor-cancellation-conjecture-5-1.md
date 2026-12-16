---
slug: korsky-2026-taylor-cancellation-conjecture-5-1
bibkey: korsky2026sumsofroots
doi: null
url: https://arxiv.org/abs/2605.27233v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/KorskyTaylorCancellationRefutation.result
---

# Korsky’s Conjecture 5.1 on Taylor cancellation

## Problem

Section 5, p. 8, states “For every $d\ge 2$ and $k\ge 1$, there exist positive integers $A_i$, integers $u_i,v_i$, and a nonzero real constant $\lambda$ such that, for infinitely many integers $M$,”

$$
\sum_{i=1}^k A_i\bigl((M+u_i)^d+v_i\bigr)^{1/d}
= L(M)+\lambda M^{-(dk-1)}+O_{d,k}(M^{-dk}),
$$

“where $L(M)$ is an integer-valued linear polynomial in $M$.” [Displayed formula](https://arxiv.org/pdf/2605.27233v1#page=8)

Page 10 expands the root as $M+u+\sum_{n\ge d-1}B_n(u,v)M^{-n}$. It asks for “positive rational weights $c_i$ and rational parameters $u_i,v_i$” with $\sum_i c_i B_n(u_i,v_i)=0$ for $d-1\le n\le dk-2$, “while the coefficient at $n=dk-1$ is nonzero.” [Finite coefficient formulation](https://arxiv.org/pdf/2605.27233v1#page=10)

## Motivation

The paper studies the integer-target gap $g_{k,d}(N)$ among $k$ roots of positive integers bounded by $N$, excluding exact integer sums. On p. 8 it says “Equivalently, after absorbing the weights $A_i$ into the radicands, one obtains” $g_{k,d}(N)\ll_{d,k}N^{-(k-1/d)}$ “for all sufficiently large $N$.” Absorbing a positive integer weight uses $A x^{1/d}=(A^d x)^{1/d}$ for a positive radicand $x$. An unrestricted gap construction can choose its radicands independently and supplies no fixed shifts and perturbations. To obtain a bound at every sufficiently large $N$ from a particular family also requires control across scales. The separate Conjecture 1.2 concerns all targets and includes an $\varepsilon$ loss. [Gap definition and Conjecture 1.2](https://arxiv.org/pdf/2605.27233v1#page=3) · [Claimed equivalence](https://arxiv.org/pdf/2605.27233v1#page=8)

## Gap

The refutation addresses the displayed family in the preregistered #44756. Its cubic case tests the positive and negative integer tails and allows repeated shifts. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44756)

## Route

For each allowed $d,k$, the Lean claim fixes positive integer weights, integer shifts and perturbations, integer slope and intercept, nonzero real $\lambda$ and a nonnegative real error constant $C$. An integer-valued affine polynomial has intercept $L(0)$ and slope $L(1)-L(0)$. Allowing slope zero also covers the stricter degree-one reading. The set of admissible nonzero integers is literally infinite. For every member the real root $y_i$ satisfies $y_i^d=(M+u_i)^d+v_i$. For even $d$ both the radicand and $y_i$ must be nonnegative. This gives the principal root on either tail, with affine term asymptotic to $|M+u_i|$ at large magnitude. Odd $d$ gives the signed real root. The signed correction has exponent $dk-1$ and the absolute remainder is bounded by $C|M|^{-dk}$.

An infinite set of integers is unbounded above or below. At $d=k=3$, a positive tail has positive radicands eventually, so its roots equal the nonnegative-base powers used for the Taylor estimate. For a negative tail take $X=-M$ and replace $(u_i,v_i,y_i)$ by $(-u_i,-v_i,-y_i)$. The cube equations become the positive-tail cube equations in $X$. The reflected affine coefficients are $(a,-b)$ and the new leading coefficient is $-\lambda$, because the exponent $8$ is even. The absolute remainder is still bounded by $CX^{-9}$.

With $S_j=\sum_i A_i v_i u_i^j$ and $Q=\sum_i A_i v_i^2$, the coefficients at orders $2,3,4,5$ are $S_0/3,-2S_1/3,S_2,-4S_3/3-Q/9$. The error through this block is $O(|M|^{-6})$. Matching with the claimed affine term and order-eight correction forces the four coefficients to vanish. The monic product $\prod_i(X-u_i)$ gives $S_3=0$ from the first three moments, with repeated shifts allowed. Thus $Q=0$, and positivity implies $v_i=0$ for every $i$. The sum then equals the matched affine term, so $|\lambda|\le C/|M|$ along the unbounded tail.

## Falsifier

A witness at $d=k=3$ would have fixed weights, shifts, perturbations, slope, intercept and $\lambda\ne 0$ and satisfy the absolute remainder bound on an infinite set of admissible integers. Its order-five constraint forces every perturbation to vanish, whereas its order-eight constraint requires a nonzero correction to the affine sum.

## Evidence

The settling declaration is `D5/S0/Certificates/KorskyTaylorCancellationRefutation.result` with type `Not claim`. Its positive-tail Taylor estimate consumes the bound for actual real roots, and its negative-tail branch consumes the signed cube equation. The same coefficient obstruction applies to the rational coefficient formulation on p. 10 at $d=k=3$. [Lean module](../D5/S0/Certificates/KorskyTaylorCancellationRefutation.lean) · [Blueprint](../Blueprint/D5/S0/Certificates/KorskyTaylorCancellationRefutation.md) · [Coefficient formulation](https://arxiv.org/pdf/2605.27233v1#page=10)

## Triage

The ordinary `escape-witness` basis uses the controlled cubic expansion and the shift-moment recurrence preregistered in #44756. The proof uses both to force every perturbation to vanish for positive weights and fixed real parameters in the cubic case. The module’s certified refutation designates `claim` and `result`. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44756)

## ASSUMED-UNVERIFIED

The actual-root Taylor bound used for this result is verified for the cubic case. The finite coefficient obstruction and the implication from an assumed actual-root Taylor bound extend to $3\le k\le d$. The general actual-root bound, the unrestricted cubic gap bound $g_{3,3}(N)\ll N^{-8/3}$, and the uniform-target exponent in Conjecture 1.2 lie outside the refutation. Publication priority beyond the inspected sources remains unverified.
