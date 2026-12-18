---
slug: florez-higuita-mukherjee-mixed-fibonacci-gcd
bibkey: florezhiguitamukherjee2019strongdivisibility
doi: 10.48550/arXiv.1701.06722
url: https://arxiv.org/abs/1701.06722v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.result
---

# Gcd of non-equivalent Lucas and Fibonacci polynomial terms

## Problem

For non-equivalent generalized Fibonacci polynomial sequences of Lucas and Fibonacci types, Flórez, Higuita and Mukherjee ask for the gcd of their terms and write, “We believe that the answer is: 1 or x.” The formal claim quantifies over all positive term indices and uses association by a unit in $\mathbb Z[X]$. Each recurrence has nonzero coefficients $d,g$ with $\gcd(d,g)=1$. The Fibonacci initials are $(0,1)$. The Lucas initials satisfy $2p_1=p_0d$ with $p_1\ne0$, $p_0$ a nonzero integer dividing $2$, and $\gcd(p_0,p_1)=\gcd(p_0,d)=\gcd(p_0,g)=1$. [§6.1(1), p. 19](https://arxiv.org/pdf/1701.06722v2#page=19) · [Definitions, pp. 2–3](https://arxiv.org/pdf/1701.06722v2#page=2) · [Lucas hypotheses, p. 5](https://arxiv.org/pdf/1701.06722v2#page=5)

## Motivation

Equivalent Lucas and Fibonacci types share both recurrence coefficients. Question (1) asks how much a Lucas term and a Fibonacci term can share when their recurrence pairs differ.

## Gap

The proposed alternatives would exclude every common divisor of degree at least two. A counterexample must satisfy both sets of initial conditions and polynomial coprimality with distinct recurrence pairs.

## Route

Take $d_L=d_F=X$, Lucas data $(p_0,p_1,g)=(2,X,1)$, and Fibonacci data $(0,1,2)$. The Lucas linear equation holds and the pairs differ in $g$. The polynomial $X$ is irreducible and fails to divide the constant polynomial $2$ because its constant coefficient is nonzero. This gives $\gcd(X,2)=1$, discharging the Fibonacci coefficient coprimality and the Lucas conditions on $p_0$ with $p_1$ and $d_L$. Since $g_L=1$, it is coprime to both $p_0$ and $d_L$. The recurrence gives $L_2=F_3=X^2+2$.

## Falsifier

The common quadratic term divides the gcd. If that gcd were associated to $1$ or $X$, the quadratic would divide a nonzero polynomial of degree zero or one.

## Evidence

`D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.result` proves the literal `Not claim`. Its axiom closure consists of `propext`, `Classical.choice`, and `Quot.sound`.

## Triage

Tier 1. The counterexample shows that changing the second recurrence coefficient can make terms at different indices coincide, even with polynomial coprimality in both recurrences. The settlement refutes the proposed universal pair of gcd values. [Preregistration #45314](https://github.com/the-omega-institute/trureturing/issues/45314)

## ASSUMED-UNVERIFIED

The bounded literature check recorded in the preregistration found no direct settlement in the inspected sources. [Preregistration #45314](https://github.com/the-omega-institute/trureturing/issues/45314)
