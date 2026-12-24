---
slug: prochno-strzelecki-2021-schatten-conjecture-1-5
bibkey: prochnostrzelecki2021approximation
doi: 10.1016/j.jat.2022.105736
url: https://arxiv.org/abs/2103.13050v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture.conjecture_one_five
  - D5/S3/Quantum/Entanglement/EntanglementBreaking/BallNet.exists_finset_net_unitBall
---

# Prochno–Strzelecki Conjecture 1.5

## Problem

For $0<p\le\infty$, $0<q\le1$ and $q\le p$, does a positive constant depending only on $p,q$ satisfy
$$
c_{p,q}\max\{1,(N^2-n+1)/N\}^{1/q-1/p}
\le d_n(S_p^N\hookrightarrow S_q^N)
$$
for every $1\le n\le N^2$? The spaces consist of all real square matrices with the unnormalized Schatten gauges. The reciprocal exponent at infinity is zero. [Conjecture 1.5](https://arxiv.org/pdf/2103.13050v1#page=10)

## Motivation

The matching approximation-number upper bound controls the best column projection. The lower bound must hold against every low-dimensional subspace.

## Gap

Proposition 4.1 and Section 2.2 give the matching upper bound via $d_n\le a_n$. Conjecture 1.5 asks for the reverse inequality with an exponent-dependent constant uniform over the full index range. [Versioned PDF](https://arxiv.org/pdf/2103.13050v1)

## Route

The proof passes a reverse cover through each quotient by a subspace of dimension less than $n$. The quotient dimension is at least $m=N^2-n+1$. Comparing the positive finite volume of the projected source ball with the volume of its dilated translates yields a lower bound uniform over all such quotients. At $m$, the reverse cover and the inequality $2^{-(m-1)/m}\ge 1/2$ give the constant $1/(2C_{q,p})$. The case $p=q$ uses a single closed ball of radius one and the $p=\infty$ case uses the operator norm. [Preregistration #43931](https://github.com/the-omega-institute/trureturing/issues/43931)

## Falsifier

For fixed admissible exponents, a sequence of admissible sizes and indices with the ratio of the width to the displayed scale tending to zero would refute the conjecture.

## Evidence

The source unit ball and target distance use the unnormalized real matrix gauges of Sections 1.1 and 2.4. A closed reverse cover at radius $C_{q,p}$ times the inverse scale supplies the volume comparison. The quantitative Lean result retains $2^{-(m-1)/m}$.

## Triage

Theorem. The single positive constant is valid for all admissible sizes and indices at fixed exponents. Prochno's subsequent paper treats Conjecture 1.4 about Gelfand numbers. [Gelfand follow-up](https://arxiv.org/abs/2611.08448v1)

## ASSUMED-UNVERIFIED

Literature priority for the quotient-volume inequality remains unverified.
