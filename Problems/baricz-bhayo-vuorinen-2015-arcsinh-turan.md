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
asserts that for every real $p>1$ and $0<x<1$,
$$
A(p,x)^2>A(p-1,x)A(p+1,x),
\qquad A(p,x)=\operatorname{arcsinh}_p(x)=\int_0^x(1+t^p)^{-1/p}\,dt.
$$

The defining integral is on p. 304. Conjecture 1 of the revised preprint
contains the same clause.
[Journal article](https://doi.org/10.2298/FIL1502303B) · [arXiv v2](https://arxiv.org/pdf/1305.0938v2)

## Motivation

The parameter enters both the power of the integration variable and the
exponent of the integrand. The midpoint inequality controls their joint
variation in the defining integral.

## Gap

In the published prior coverage located by the preregistration search,
the gap on the journal domain is the interval
$1<p<1+\frac{\log 2}{2}$ with $0<x<1$. Theorem 1 of MathDB:2611.00023v1,
submitted by MJ Kang, proves strict concavity for
$p>\frac{\log 2}{2}$ and $x>0$. Its midpoint inequality and the
arithmetic–geometric mean inequality give the Turán bound for
$p>1+\frac{\log 2}{2}$. At equality in this parameter cutoff, continuity
extends concavity to the lower endpoint $p-1=\frac{\log 2}{2}$.
Equality in the midpoint concavity inequality would force the function
to be affine on the whole chord, contradicting strict interior concavity.
[Versioned preprint](https://mathdb.com/pdf/2611.00023v1) · [Search scope](https://github.com/the-omega-institute/trureturing/issues/35809)

## Route

For $p,x>0$, the substitution $t=e^s$ gives
$$
A(p,x)=\int_{-\infty}^{\log x} K(p,s)\,ds,
\qquad K(p,s)=\exp\!\left(s-\frac{\log(1+e^{ps})}{p}\right).
$$
The support is the half-line $s\le\log x$. For $r>0$ and $0<q<1$,
weighted AM–GM gives
$$
H(q)=-q\log q-(1-q)\log(1-q),
\qquad H(q)+q\log r\le\log(1+r),
$$
with equality at $q=\frac{r}{1+r}$. Hence
$\log K(p,s)\le(1-q)s-\frac{H(q)}{p}$, with equality at
$q=\frac{e^{ps}}{1+e^{ps}}$.

Let $p_0,p_1>0$ be distinct and take $a,b>0$ with $a+b=1$.
Set $m=ap_0+bp_1$, $z=au+bv$ and $q=\frac{e^{mz}}{1+e^{mz}}$.
Using this weight at both endpoints gives
$$
K(p_0,u)^aK(p_1,v)^b\le K(m,z)\exp(-D H(q)),
\qquad
D=\frac{a}{p_0}+\frac{b}{p_1}-\frac{1}{m}
 =\frac{ab(p_0-p_1)^2}{p_0p_1m}>0.
$$

Extend each kernel by zero outside $(-\infty,\log x]$. This half-line is
convex, and the positive powers vanish when an endpoint lies outside it.
The kernels are measurable and integrable there since $K(p,s)\le e^s$
and the nonnegative penalized kernel is bounded above by $K(m,s)$.
Prékopa–Leindler therefore gives
$$
A(p_0,x)^aA(p_1,x)^b
\le \int_{-\infty}^{\log x}
   K(m,s)\exp\!\left(-D H\!\left(\frac{e^{ms}}{1+e^{ms}}\right)\right)\,ds
< A(m,x).
$$
The second comparison is strict because $D$ and the entropy are positive,
so the difference of the two integrands is positive throughout
$(\log x-1,\log x]$, an interval of positive length. Use $p_0=p-1$,
$p_1=p+1$ and $a=b=\frac{1}{2}$. The endpoint integrals are nonnegative,
so squaring the strict square-root inequality gives the journal formula.

## Falsifier

A point in the journal domain with a nonpositive Turán difference would
falsify the claim. The proof requires the exact integral substitution,
positive measure of the penalty region and positivity of the reciprocal
gap for every distinct pair of positive parameters.

## Evidence

The Lean theorem uses the real interval integral and real powers from
the ordinary-concavity module. The proof uses the one-dimensional
`Real.prekopaLeindler` inequality on measurable extended nonnegative
real-valued functions.
[Lean theorem](../D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhTuran.lean) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/35809)

## Triage

### What the settlement shows

For $p,x>0$ the integral is positive. The intermediate multiplicative
inequality for distinct positive parameters therefore establishes strict
log-concavity in the positive parameter for each $x>0$. Midpoint weights give the Turán inequality
for every $x>0$ and every step $h$ with $0<h<p$.

## ASSUMED-UNVERIFIED

Priority outside the preregistration search and replay of the MathDB
certificate remain unverified.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35809)
