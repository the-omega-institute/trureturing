---
slug: benaim-lobry-sari-strickler-2025-conjecture-2
bibkey: benaimlobrysaristrickler2025dispersal
doi: 10.48550/arXiv.2407.07553
url: https://arxiv.org/abs/2407.07553v2
triage: theorem
motivation_gids:
  - D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result
  - D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.correctedLimits
---

# Growth limits for three seasons of unidirectional migration

## Problem

Michel Benaïm, Claude Lobry, Tewfik Sari and Edouard Strickler state
Conjecture 2 in *Dispersal-induced growth or decay in a time-periodic
environment. The case of reducible migration matrices*, arXiv:2407.07553v2,
§3.2.2, p. 30.

> For the system (39) we conjecture that for all $T > 0$, $\Lambda(\infty,T)=b$ and for all $m > 0$, $\Lambda(m,\infty)=(a+b-m)/2$.

Equation (39) uses the three generators in (40) for equal seasons of length
$h=T/3$, in chronological order $A_1,A_2,A_3$. The source has $b\le a$.
On column states the monodromy is
$M=e^{h A_3}e^{h A_2}e^{h A_1}$, with growth $\Lambda=T^{-1}\log\rho(M)$.
Conjecture 3 concerns system (41), which exchanges the middle and last
seasons. [Primary source](https://arxiv.org/pdf/2407.07553v2#page=29)
· [Preregistration #36460](https://github.com/the-omega-institute/trureturing/issues/36460)
· [Library note](../Library/LinearAlgebra/benaimlobrysaristrickler2025dispersal.md)

## Motivation

Each seasonal migration matrix is reducible, while the average migration
graph is a directed cycle. The exact limits distinguish the large-migration
effect at a fixed period from the large-period effect at a fixed migration
rate.

## Gap

Theorem 15, with the hypotheses checked in the proof of Proposition 26,
already gives $\Lambda(m,T)\ge b$. The proposed second limit falls strictly
below $b$ for $m>a-b$, so the published comparison implies the refutation.
The literature search recorded in #36460 located no previous exact pair
of limits within its stated scope. [Theorem 15](https://arxiv.org/pdf/2407.07553v2#page=13)
· [Proposition 26 proof](https://arxiv.org/pdf/2407.07553v2#page=31)

## Route

Write $d=a-b-m$, $u=e^{dh}$, and let $v=mh$ when $d=0$ and
$v=(m/d)(u-1)$ otherwise. The square-zero exponential at $d=0$ and
shear conjugation at $d\ne0$ give the literal identity
$M=e^{bT}K^3$, where $K$ has rows $(0,0,1)$, $(u,0,0)$ and $(v,1,0)$.
A positive eigenvector gives $y^3=vy+u$ for the positive Perron root $y$.
The identity $\rho(M)=e^{bT}y^3$ gives
$\Lambda=b+\log(y^2)/(2h)$. With $y\ge1$ and $v\le y^2\le v+u$,
the three signs of $d$ give the long-period limit. At fixed $h>0$, the
large-migration limit follows from $u\to0$ and $v+u\to1$.

## Falsifier

At $(a,b,m)=(1,-1,3)$, the actual long-period limit is $-1$ and
the predicted limit is $-3/2$. The witness satisfies $b\le a$,
$a>0>b$, and $a+2b<0$.

## Evidence

`D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result` negates the
published conjunction, with each limit over the positive tail of its
real parameter. `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.correctedLimits`
gives the two exact limits on the same literal model.

## Triage

- **Proved.** At every fixed $T>0$, $\lim_{m\to\infty}\Lambda(m,T)=b$.
- **Proved.** At every fixed $m>0$,
  $\lim_{T\to\infty}\Lambda(m,T)=\max\{b,(a+b-m)/2\}$ for $b\le a$.
- **Proved.** The exact limit at $(1,-1,3)$ refutes Conjecture 2.

## ASSUMED-UNVERIFIED

Literature priority outside the search scope recorded in #36460.
