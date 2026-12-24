---
slug: savchenko-2026-finite-section-summability
bibkey: savchenko2026finitesections
doi: null
url: https://arxiv.org/abs/2612.17583v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/PowerSeries/BalaBilateralLog
---

# Savchenko Conjecture 1 on finite-section summability

## Problem

For a summable sequence $(f_k)_{k\ge1}$ of nonnegative reals with infinitely many positive terms, put $f=\sum_{k\ge1} f_k\le1$ and let $m$ be the first positive index. For every $n\ge m$ let $1+\theta_n$ be the unique nonnegative root of $\sum_{k=1}^n f_k x^k=1$. The root satisfies $\theta_n>0$. Savchenko asks whether for every real $\alpha\ge0$
$$
\sum_{n=m}^\infty n^\alpha\theta_n<\infty
\quad\Longleftrightarrow\quad
f=1\quad\text{and}\quad\sum_{k=1}^\infty k^{\alpha+1}f_k<\infty .
$$
[Conjecture 1](https://arxiv.org/html/2612.17583v1#id1405.1)

## Motivation

The coefficient moment gives a test for a series defined implicitly by the roots of the truncation polynomials. The frozen Bala module supplies a neighboring instance of using coefficient estimates to prove summability of power-series expressions. The Savchenko proof obtains its estimate directly from the finite-section equation. [Frozen power-series module](../D5/S3/Analytic/PowerSeries/BalaBilateralLog.lean) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44801)

## Gap

The source establishes sufficiency for all $\alpha\ge0$ and necessity for $\alpha\ge1$. The full necessity claim includes $0\le\alpha<1$. The Lean formulation uses $f_0=0$ to extend the sequence to natural indices. The total mass and moment are taken from 1 and the displacement series starts at $m$. [Original §4](https://arxiv.org/html/2612.17583v1#id1384.1)

## Route

Let $d_n=1-\sum_{k=1}^n f_k$ and $S_n=\sum_{0\le i<n}d_i$. The root equation gives $m f_m\theta_n\le d_n\le\theta_nS_n$. The resulting recurrence $S_{n+1}\le(1+\theta_n)S_n$ bounds the cumulative deficits when the displacements are summable, forcing unit mass. At unit mass, summation interchange converts weighted deficits to the coefficient moment using bounds on $\sum_{1\le n<k}n^\alpha$. The lower deficit bound gives the reverse implication.

## Falsifier

An admissible sequence and exponent for which exactly one side of the equivalence holds would falsify the conjecture. A failure of either deficit bound on an admissible section would invalidate the stated proof route.

## Evidence

The frozen Lean theorem is `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.conjecture_one`. [Frozen state](../Golden/Frozen/state/D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.lean.json) Its Lean proof uses the geometric-sum expansion, a uniform bound on cumulative deficits, and nonnegative summation interchange. The root identification ties the displacement to the one-based polynomial for all $n\ge m$. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44801)

## Triage

Tier 1. The source specifies a single equivalence with both directions and a fixed root convention.

## ASSUMED-UNVERIFIED

The preregistration records the bounded prior-solution search. Exhaustive coverage of later versions and independent solutions remains unverified.
