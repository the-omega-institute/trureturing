---
slug: baricz-bhayo-vuorinen-2015-arcsinh-turan
bibkey: bariczbhayovuorinen2015generalizedinverse
doi: 10.2298/FIL1502303B
url: https://real.mtak.hu/27183/1/Generalized%20inverse%20trigonometric%20functions.pdf
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhTuran.result
---

# Strict Turán inequality for generalized arcsinh

## Problem

The Turán clause of Conjecture 2.4 in Filomat 29(2), p. 306,
asserts that, for every real $p>1$ and $0<x<1$,
$$
A(p,x)^2>A(p-1,x)A(p+1,x),
qquad A(p,x)=int_0^x(1+t^p)^{-1/p},dt.
$$

The defining integral is on p. 304. The same clause is Conjecture 1 of
the revised preprint. [Journal article](https://doi.org/10.2298/FIL1502303B) · [arXiv v2](https://arxiv.org/pdf/1305.0938v2)

## Motivation

The same parameter enters both the power of the integration variable
and the exponent of the integrand. The midpoint inequality controls their
joint variation in the defining integral.

## Gap

MathDB:2611.00023v1, submitted by MJ Kang, proves strict ordinary
concavity on $((log 2)/2,infty)$ for each $x>0$. It gives the Turán
inequality for $p>2$ and $0<x<1$. Its concavity result yields the
inequality for $p>1+(log 2)/2$ and each $x>0$ by Jensen and AM–GM.
Continuity and strict interior concavity also give the endpoint
$p=1+(log 2)/2$. The remaining interval has $1<p<1+(log 2)/2$.
[Versioned preprint](https://mathdb.com/pdf/2611.00023v1)

## Route

Set $t=e^s$ and integrate
$K(p,s)=exp(s-log(1+e^{ps})/p)$ over $slelog x$. Weighted AM–GM
gives $log(1+r)ge H(q)+qlog r$ for $r>0$ and $0<q<1$, where
$H(q)=-qlog q-(1-q)log(1-q)$. Equality holds at $q=r/(1+r)$.

For positive weights $a+b=1$, let $m=ap_0+bp_1$, $z=au+bv$ and
$q=e^{mz}/(1+e^{mz})$. Use the same weight at both endpoints to obtain
$$
K(p_0,u)^aK(p_1,v)^b
le K(m,z)exp(-D H(q)),qquad
D=rac{ab(p_0-p_1)^2}{p_0p_1m}.
$$

Prékopa–Leindler applies to the kernels restricted to the common half-line.
With distinct positive parameters, the entropy and $D$ are positive, so
the penalized kernel has strictly smaller integral than $K(m,cdot)$.
At $p_0=p-1$ and $p_1=p+1$, take equal weights and square.

## Falsifier

A point in the journal domain with a nonpositive Turán difference would
falsify the claim. The proposed route requires the exact integral
substitution, positive measure of the penalty region, and positivity of
the reciprocal gap for every distinct pair of positive parameters.

## Evidence

The source definition is the real interval integral from the ordinary
concavity dossier. The proof uses the one-dimensional `Real.prekopaLeindler`
inequality on measurable extended nonnegative real-valued functions.
[Source statement](https://arxiv.org/pdf/1305.0938v2) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/35809)

## Triage

The intermediate multiplicative inequality allows any distinct positive
parameters and positive interpolation weights adding to one. With midpoint
weights it gives the same Turán inequality for any $x>0$ and step $h$
satisfying $0<h<p$.

## ASSUMED-UNVERIFIED

The bounded search found no proof of the full journal domain in the sources
searched. Priority outside that search and replay of the MathDB certificate
remain unverified. [Search scope](https://github.com/the-omega-institute/trureturing/issues/35809)
