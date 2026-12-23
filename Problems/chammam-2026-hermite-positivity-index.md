---
slug: chammam-2026-hermite-positivity-index
bibkey: chammam2026indexofpositivity
doi: null
url: https://arxiv.org/pdf/2611.33244v1#page=9
triage: theorem
motivation_gids:
  - D5/S3/Analytic/ChammamCauchyPositivity.series_cauchyPower
---

# Chammam’s Question 7.2 on the Hermite positivity index

## Problem

Wathek Chammam poses Question 7.2 in §7 of *On the index of positivity of
linear functionals: a complement to the Hermite case and new examples*
(2026), arXiv:2611.33244v1.

> What is the exact value of $\operatorname{Ind}_p(\mathcal H)$? Is
> $I_p(\mathcal H)$ an interval, and is $\mathcal H^\lambda$
> positive-definite for all $\lambda\in(0,2]$?

The normalized functional $\mathcal H$ on $\mathbb R[X]$ has moments
$\mathcal H(X^{2k})=(2k)!/(4^kk!)$ and $\mathcal H(X^{2k+1})=0$.
For a normalized functional $u$, the coefficient of degree $n$ in
$G_u$ is $u(X^n)$, and $u^s$ has formal moment series
$\exp(s\log G_u)$. The positivity set $I_p(u)$ consists of the
nonnegative $s$ for which $u^s(p^2)\ge 0$ for every $p\in\mathbb R[X]$.
Its extended-real supremum is the index $\operatorname{Ind}_p(u)$.
Positive-definiteness requires $u^s(p^2)>0$ for every nonzero $p$.
[Question 7.2](https://arxiv.org/html/2611.33244v1#S7.Thmtheorem2) ·
[Library note for the paper](../Library/Algebra/chammam2026indexofpositivity.md)

## Motivation

Lemma 2.3 identifies real Cauchy powers with scaling the formal log-moments.
Composition therefore multiplies exponents. If $\mathcal H^s$ were
positive for some $s>2$, a positive functional would yield the Hermite
moments by taking its Cauchy power with exponent $1/s<1/2$.

## Gap

Theorem 7.1 gives positive-definiteness at 1 and 2 and excludes real
exponents above 5. Section 7 reports positive Hankel determinants
through order 25 at $s=2.1,2.3,2.5$ and a negative determinant at
$s=2.7$. The exact exclusion needs a certificate for every real $s>2$,
including exponents arbitrarily close to 2. Strict positivity below 2
also needs control of every nonzero polynomial square.
[Section 7](https://arxiv.org/html/2611.33244v1#S7)

## Route

For a normalized $u$, let $A$ be multiplication by $X$ and set
$Pp=u(p)1$. For $0\le\lambda\le 1$, put
$D_\lambda=I+(\sqrt\lambda-1)P$ and define
$u_\lambda(p)=u(p(D_\lambda A D_\lambda)1)$.
The operator $D_\lambda A D_\lambda$ is symmetric for the form $u(pq)$.
Its functional has nonnegative square values whenever $u$ does.
The rank-one recurrence gives $G_{u_\lambda}=(1-\lambda K)^{-1}$ with
$K=1-G_u^{-1}$. In degree $n$ this is a sum over $0\le j\le n$ because
$K$ has zero constant term. For $0<r<1$, the normalized
$\operatorname{Beta}(r,1-r)$ average replaces $\lambda^j$ by
$r(r+1)\cdots(r+j-1)/j!$, with value one at $j=0$. The resulting
binomial series is $G_u^r$. Linearity gives the mixture identity on
every real polynomial.

Assume $s>2$ and $u=\mathcal H^s$ is positive. Set $r=1/s$ and
$C=1+u(X^2)\ge 1$. For $0<y<1$ and any polynomial $k$, take
$Q=(1+X^2k)^2+(Xyk)^2$. The deformed second moment is
$\lambda[u(X^2)+(\lambda-1)u(X)^2]$. This is at most $y^2$ on
$0\le\lambda\le y^2/C$. The identity

$$
4y^2Q=y^2(1+2X^2k)^2+(2Xy^2k+X)^2+3y^2-X^2
$$

then gives $u_\lambda(Q)\ge 1/2$. Outside this window $u_\lambda(Q)$
remains nonnegative on $[0,1]$. Since $u^r=\mathcal H$, the Beta average
gives $\mathcal H(Q)\ge c y^{2r}$ with
$c=1/(2r B(r,1-r)C^r)>0$ independent of $y$ and $k$.

Let $h_{2m}(X)=\mathrm{He}_{2m}(\sqrt{2}X)$ for the probabilists’
Hermite polynomial $\mathrm{He}_{2m}$. Set $q=h_{2m}/h_{2m}(iy)$.
Evenness gives $q=1+(X^2+y^2)k$ for a real polynomial $k$. The norm
$\mathcal H(h_{2m}^2)=(2m)!$ and the first two terms of the even
expansion give $|h_{2m}(iy)|\ge(2m-1)!!(1+2my^2)$. With
$(2m)!/((2m-1)!!)^2\le 2m$, this yields
$\mathcal H(q^2)\le 2m/(1+2my^2)^2\le y$ whenever
$m\ge\max(1,y^{-5})$. For real $x$,

$$
Q(x)=\frac{y^2}{x^2+y^2}+\frac{x^2}{x^2+y^2}q(x)^2.
$$

The first term has Gaussian expectation at most $4y$, so
$\mathcal H(Q)\le 5y$. This contradicts the lower bound at sufficiently
small $y$, since $2r<1$.

For exponent 2, the ordinary convolution of the Hermite moments gives
a mixture of sign-symmetric evaluations at $\pm\sqrt{VR}$, where $R$
has density $R e^{-R}$ on $(0,\infty)$ and
$V=TU+(1-T)(1-U)$. Here $T$ is uniform on $(0,1)$ and $U$ has the
$\operatorname{Beta}(1/2,1/2)$ law. The mixture integrates over the
three parameters independently. For each $V>0$, the radial integral
gives a strictly positive value to every nonzero square, because a
nonzero polynomial has only finitely many real zeros. For $0<s<2$,
use $u=\mathcal H^2$ and $r=s/2$. For each nonzero square, the value
under $u_\lambda$ is positive at $\lambda=1$ and continuous in
$\lambda$. The Beta density is positive on $(0,1)$, so the average
is strictly positive. At exponent zero the functional is evaluation
at zero.

## Falsifier

A positive power at any $s>2$ would falsify the exclusion.
A nonzero polynomial with nonpositive square value at any
$s\in(0,2]$ would falsify positive-definiteness. A mismatch in
any Hermite raw moment would invalidate the identification with
the published question.

## Evidence

The Lean statement
D5/S3/Analytic/ChammamHermiteIndex.chammam_q7_2
specifies both raw moment formulas, $I_p(\mathcal H)=[0,2]$,
$\operatorname{Ind}_p(\mathcal H)=2$ in the extended reals, and
the exact strict-positivity set $(0,2]$ among positive exponents.
The statement uses the normalized functional and the ordinary formal
Cauchy powers of the cited scaling theorem.

## Triage

Tier 1. The admission basis is an open-problem resolution of the
named external question, with a symbolic exclusion for all real
exponents above 2 and a proof of strict positivity on $(0,2]$.
[Issue #44189](https://github.com/the-omega-institute/trureturing/issues/44189)

## ASSUMED-UNVERIFIED

Chammam attributes the general interval property to Sfaxi’s 2024
article. The issue records a comparison with that article’s abstract.
The full 2024 text and historical priority for the exact Hermite
endpoint remain unverified.
[Sfaxi 2024](https://doi.org/10.1007/s00009-024-02636-x)
