---
slug: sun-chen-2025-gudermannian-conjecture-5
bibkey: sunchen2025gudermannian
doi: 10.2298/AADM230809021S
url: https://pefmath.etf.bg.ac.rs/vol19num1/AADM-Vol19-No1-130-149.pdf
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.claim
  - D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.result
---

# Sun–Chen Gudermannian Conjecture 5

## Problem

Jun-Ling Sun and Chao-Ping Chen, *Applicable Analysis and Discrete
Mathematics* 19(1) (2025), 130–149, define
$\operatorname{gd}(x)=\int_0^x\operatorname{sech}(t)\,dt$ on p. 131.
Conjecture 5 on p. 136 states

> Conjecture 5. Let $x>0$. Then
>
> $$\operatorname{gd}(x)<\frac{\frac{59}{35}x}{\frac{24}{35}+\left(1+\frac{47}{105}x^2\right)^{59/94}}.$$

Write $R(x)$ for the displayed right-hand side.
[Publisher PDF, page 7](https://pefmath.etf.bg.ac.rs/vol19num1/AADM-Vol19-No1-130-149.pdf#page=7) · [DOI](https://doi.org/10.2298/AADM230809021S)

## Motivation

Equation (17) describes a near-origin approximation. Equation (18)
matches coefficients through degree seven, giving an $O(x^9)$
difference as $x\to0$. Conjecture 5 separately proposes the strict
inequality for every positive real input.

## Gap

At $x=8$, the separating bounds are
$R(8)<3/2<38/25<\operatorname{gd}(8)$. The strict reverse holds
throughout the real interval $[8,\infty)$.

## Route

Put $B(x)=1+(47/105)x^2$. At eight let $B=B(8)=3113/105$
and $T=872/105$. The exact inequalities $T^2<(7/3)B$ and
$(7/3)^4<B$ give $T^8<B^5$. Since $B>1$ and $5/8<59/94$,
$T<B^{5/8}<B^{59/94}$, which yields $R(8)<3/2$.

The derivative of $\arctan(\sinh x)$ is $1/\cosh x$ and the
value at zero is zero, giving the defining integral. The exponential
bounds $e^8\ge41$ and $e^{-8}<1$ imply $\sinh 8>20$. The reciprocal
arctangent identity, $\arctan(1/20)<1/20$, and $\pi>157/50$
give $\operatorname{gd}(8)>38/25$.

For $x\ge8$, $1<B(x)<x^2$ yields $B(x)^{35/94}<x$.
The inequality $24x<4x^2-35$ then gives
$24-(4x^2-35)/B(x)^{35/94}<0$. The quotient rule expresses
$R'(x)$ as this factor times
$59/(24+35B(x)^{59/94})^2$. Thus $R$ decreases on the tail,
while $\operatorname{gd}$ increases.

## Falsifier

The admissible input is the positive real number $8$.
The strict reverse $R(8)<\operatorname{gd}(8)$ contradicts the
published strict upper bound at that input.

## Evidence

The Lean definition `claim : Prop` quantifies over all positive real
$x$. The theorem `result : ¬ claim` uses the proved strict reverse
on $[8,\infty)$ at $x=8$. The formal development uses the pinned
official Mathlib backend.
[Lean source](../D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.lean) · [Source note](../Library/Asymptotics/sunchen2025gudermannian.md) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/35903)

## Triage

- **Proved.** Conjecture 5 is false at the positive real input $8$.
  The two rational bounds strictly separate the proposed bound and the
  Gudermannian there.
- **Proved.** The strict reverse holds for every real $x\ge 8$ by the
  opposite monotonicities and the separation at eight. The result rules
  out the proposed expression as a global upper bound.
- **Open here.** The first crossing, the smallest positive integer
  counterexample and the range below eight are outside the proved estimate.

## ASSUMED-UNVERIFIED

The bounded literature search identified no explicit earlier resolution
or erratum. Coverage and priority beyond the sources recorded in the
preregistration remain unverified.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35903)
