---
slug: baricz-bhayo-vuorinen-2015-arcsinh-concavity
bibkey: bariczbhayovuorinen2015generalizedinverse
doi: 10.2298/FIL1502303B
url: https://real.mtak.hu/27183/1/Generalized%20inverse%20trigonometric%20functions.pdf
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.claim
  - D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.result
---

# Parameter concavity of generalized arcsinh

## Problem

The first sentence of Baricz, Bhayo and Vuorinen's Conjecture 2.4
in Filomat 29(2), p. 306, reads

> For $x\in(0,1)$ fixed, the function $p\mapsto\operatorname{arcsinh}_p(x)$ is strictly concave on $(0,\infty)$.

Write $A(p,x)=\operatorname{arcsinh}_p(x)=\int_0^x(1+t^p)^{-1/p}\,dt$
as on p. 304. The statement quantifies over every real $x$ with
$0<x<1$ and asserts strict concavity as a function of $p>0$.
[Journal article](https://doi.org/10.2298/FIL1502303B)

## Motivation

Ordinary concavity imposes a midpoint inequality on three values of
the integral at the same $x$. The factor $2^{-1/p}$ controls the
integral near $p=0$ and gives a rational comparison at reciprocal
integer parameters.

## Gap

At $x=1/4$, the average of the values at $p=1/24$ and $p=1/8$
exceeds the value at $p=1/12$ by at least $1/4096$.
The result is the negation of the quantified strict-concavity sentence.

## Route

For $p,x>0$ put $m=\min(x,1)$. On $[0,m]$, $1+t^p\le2$.
For $t>0$, $(t^{p/2}-1)^2\ge0$ gives $2t^{p/2}\le1+t^p$.
Raising to the negative power $-1/p$ and integrating yields

$$
m2^{-1/p}\le A(p,x)\le 2\sqrt{x}\,2^{-1/p}.
$$

The left bound uses nonnegativity over $[m,x]$. The right bound
integrates $t^{-1/2}$ over $(0,x)$. For $x=1/4$, this gives
$A(1/12,x)\le 1/4096$ and $A(1/8,x)\ge 1/1024$.
Together with $A(1/24,x)\ge0$, the endpoint average is at least
$1/2048$.

## Falsifier

The witness uses the defining integral and the same $x=1/4$ at all
three parameters. The parameters are positive and $1/12$ is the
arithmetic midpoint of $1/24$ and $1/8$. A bound in the opposite
direction or a nonpositive certified gap would fail to refute concavity.

## Evidence

The Lean definition uses the real interval integral and `Real.rpow`.
`claim` is the quantified `StrictConcaveOn` statement, and `result`
has type `¬ claim`. The estimate uses standard interval-integral and
real-power results from pinned Mathlib.
[Lean source](../D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.lean) · [Problem #35555](https://github.com/the-omega-institute/trureturing/issues/35555)

## Triage

The same estimates force failure of ordinary concavity on every
initial parameter interval $(0,b)$ with $b>0$, for each $x>0$.
Choose a positive integer $n$ with $2^n>4\sqrt{x}/m$ and $1/(2n)<b$.
For endpoints $1/(6n)$ and $1/(2n)$, the average is at least
$(m/2)2^{-2n}$. At the midpoint $1/(3n)$ the value is at most
$2\sqrt{x}\,2^{-3n}$, which is strictly smaller.

The journal's unit-step Turán inequality and the narrower arXiv v1
ordinary-concavity assertion on $(1,\infty)$ are separate questions.
All three parameters in the concrete witness lie below 1.
[Journal article](https://doi.org/10.2298/FIL1502303B) · [arXiv v1](https://arxiv.org/pdf/1305.0938v1)

## ASSUMED-UNVERIFIED

The bounded search recorded in the problem issue found no prior
settlement of the exact journal sentence. Literature coverage and
priority beyond the searched sources remain unverified.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35555)
