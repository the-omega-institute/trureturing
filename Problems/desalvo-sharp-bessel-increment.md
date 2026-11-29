---
slug: desalvo-sharp-bessel-increment
bibkey: desalvo2026besselapproximation
doi: 10.48550/arXiv.2611.00263
url: https://arxiv.org/html/2611.00263v2#S8.Thmtheorem1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Bessel/SharpSteinIncrement.result
---

# The sharp Bessel increment factor

## Problem

> Prove the observed $\sup_{j}[G(j{+}1)/\nu+F(j{-}1)/(j(j{+}k))]=(1{+}o(1))/\nu$ with the explicit analogue of $(1{-}e^{-\lambda})$, sharpening the constant $3$ in $\Lambda_{k,\nu}$.

DeSalvo’s equation (8) takes $j\ge 1$ and uses the mass in equation (2) with $k\in\mathbb N$ and $\nu=a^2/4>0$.

## Motivation

The sharp coefficient replaces the closed bound on the indicator increment used in the paper’s Bessel approximation estimates. [Preregistration #35540](https://github.com/the-omega-institute/trureturing/issues/35540)

## Gap

Equation (8) identifies the supremum by an envelope. Open Problem 8.1 asks for its value and its explicit limiting correction. The bounded literature check is recorded in the preregistration.

## Route

Detailed balance cancels the increment of the two tails in consecutive envelope values. The remaining difference is $F(j-1)(1/d_j-1/d_{j+1})>0$, where $d_j=j(j+k)$. The first balance therefore gives the sharp value $(1-p_0)/\nu$ only at $j=1$. The sign of each of the three indicator coefficients follows from the two tail-ratio comparisons. The singleton at the given index attains the corresponding envelope.

## Falsifier

At an admissible parameter, an envelope value at a later index at least its value at the first index, or an indicator increment greater in absolute value than its local envelope, would refute the corresponding assertion.

## Evidence

The official Mathlib module proves the exact positive-index maximum, its unique index, and the fixed-order limit. The first balance and total mass also give $p_0\le(k+1)/(k+1+\nu)$.

## Triage

### What the settlement shows

The factor $\Lambda_{k,\nu}$ in Theorem 2.5(a) equals $(1-p_0)/\nu$ for every $\nu>0$ and $k\in\mathbb N$. This replaces the closed bound wherever the paper uses $\Lambda_{k,\nu}$ or its explicit upper bound, including the $\Lambda^*$ term of Theorem 5.6. The estimate for $\Gamma_{k,\nu}$, which controls solution values, has a separate statement. [Exact result](../Blueprint/D5/S3/Analytic/Bessel/SharpSteinIncrement.md)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded preregistration screen remains unverified. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/35540)
