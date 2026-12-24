---
slug: ding-2026-original-indicator-transcendence
bibkey: ding2026reduction
doi: null
url: https://arxiv.org/abs/2612.17056v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.ding_q5_a_four
---

# Transcendence of Ding’s original indicator series for every modulus

## Problem

Question 5 asks to “Determine the minimal 2-Mahler functional equations
satisfied by the generating functions of $a_m(n)$, $b_2(n)$, and
$s_{\mathrm{TM}}(n)$, and establish their transcendence over $\mathbb Q(x)$
and algebraic independence relative to the Stern generating function.”
The clause here is transcendence of the original indicator series
$A_m(x)=\sum_{n\ge0}a_m(n)x^n$ for every integer $m\ge2$.
[Question 5](https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1) ·
[Problem #44776](https://github.com/the-omega-institute/trureturing/issues/44776)

| Source clause | Lean counterpart |
| --- | --- |
| Every integer modulus $m\ge2$ | `m : ℕ` with `2 ≤ m` represents exactly this range. |
| $a_m(0)=0$, $a_m(1)=1$, and for $n\ge1$, $a_m(2n)=a_m(n)$ and $a_m(2n+1)=a_m(n)+a_m(n+\mathbf 1_{m\nmid a_m(n)})$ | `OriginalRecurrence m f` requires these equations on a natural-valued sequence. `sourceSolution m` supplies a solution, and the proof uses uniqueness to identify every such `f` with `a m`. |
| $A_m(x)=\sum_{n\ge0}a_m(n)x^n$ | `indicatorSeries f : PowerSeries ℚ` casts the coefficients to $\mathbb Q$. |
| Transcendence over $\mathbb Q(x)$ in $\mathbb Q((x))$ | The first conjunct of `ding_q5_original_indicator` uses the fraction-field algebra on `LaurentSeries ℚ` and its power-series embedding. |
| Absence of nonzero bivariate polynomial identities in $\mathbb Q[[x]]$ | The second conjunct excludes `Polynomial.aeval (indicatorSeries f) P = 0` for every nonzero `P : Polynomial (Polynomial ℚ)`. |

[Equation (10.1)](https://arxiv.org/html/2612.17056v2#S10.E1)

## Motivation

Ding’s prefix-freezing lemma describes the digit transitions when
$m$ divides the current coefficient. Theorem 7 gives unboundedness
and the exact 2-kernel rank. The transcendence proof uses quantitative
information about the full coefficient sums on dyadic levels.
[Lemma 8](https://arxiv.org/html/2612.17056v2#Thmlemma8) ·
[Theorem 7](https://arxiv.org/html/2612.17056v2#Thmtheorem7)

## Gap

Passing from the formal series to real values near 1 requires a
multiplicative evaluation on absolutely summable series. Passing
from a relation over $\mathbb Q(x)$ to a relation in $\mathbb Q[[x]]$
requires preservation of a nonzero polynomial when clearing
denominators and injectivity of the power-series embedding.

## Route

Writing $(u,v)=(a_m(n),a_m(n+1))$ at a positive parent gives children
$(u,w)$ and $(w,v)$, with $w=2u$ when $m\mid u$ and $w=u+v$ otherwise.
Induction gives $(a_m(2^j),a_m(2^j+1))=(1,j+1)$. The index
$q=2^{m-1}+1$ therefore has value $m$. Its descendants remain
divisible by $m$, and the sum over $[2^d q,2^d(q+1))$ is $m3^d$.
For the upper estimate, assign each parent mass $u$ if $m\mid u$
and $u+v$ otherwise. The two child masses sum to at most three
times the parent mass, and the mass at index 1 is 2. For $k\ge m-1$
this gives
```math
m3^{k-(m-1)}\le\sum_{2^k\le n<2^{k+1}}a_m(n)\le2\cdot3^k.
```

At $x_k=\exp(-2/2^k)$ the weight is at least $\exp(-4)$ on the
$k$th level. The prefix contributes at most $3^k$, and level $k+h$
contributes at most $(3^k/2)(3/4)^h$. Consequently
```math
\exp(-4)m3^{k-(m-1)}\le A_m(x_k)\le3\cdot3^k.
```
The gap $1-x_k$ is between $2\exp(-2)(1/2)^k$ and $2(1/2)^k$.
The absolute Cauchy product transports a formal polynomial identity
to real evaluation at each $x_k$. For each nonzero coefficient $p_i$,
factor out its order $r_i$ of vanishing at 1. The remaining factor
has magnitude bounded above and away from zero along the radii
eventually. The corresponding term has magnitude bounded by positive
multiples of $(3^i/2^{r_i})^k$. The bases are distinct by comparing
prime-3 valuations after cross multiplication. Dividing by the
largest base to the power $k$ leaves its term bounded away from
zero while the sum of all other terms tends to zero.

## Falsifier

A modulus $m\ge2$ and nonzero $P\in\mathbb Q[x][Y]$ with
$P(x,A_m(x))=0$ coefficientwise would refute the conclusion. At the
intermediate stages, a violated dyadic or radial bound at any
$k\ge m-1$ would refute the corresponding estimate.

## Evidence

The proof checks the positive-parent recurrence and its uniqueness,
the exact mass estimates, summation on the absolutely evaluable
subalgebra, and finite dominance. Denominator clearing uses Mathlib’s
fraction-ring algebraicity theorem. The power-series embedding agrees
with the polynomial scalar map and is injective.
[Lean proof](../D5/S1/Recurrence/DingOriginalIndicator/Transcendence.lean) ·
[Blueprint](../Blueprint/D5/S1/Recurrence/DingOriginalIndicator/Transcendence.md)

## Triage

### What the settlement shows

The original indicator series is transcendental for every $m\ge2$ by
`D5/S1/Recurrence/DingOriginalIndicator/Transcendence.ding_q5_original_indicator`.
A divisible cylinder produces the lower growth bound, and the finite
separation of rates by powers of 2 and 3 excludes every polynomial
relation. In particular the series is nonrational for each modulus.
The argument applies to every sequence satisfying (10.1). Minimal
2-Mahler orders, the other named series, and algebraic independence
relative to the Stern series are separate clauses of Question 5.

## ASSUMED-UNVERIFIED

Exhaustiveness of literature coverage and publication priority are
unverified. The source-faithful theorem concerns the original
indicator transcendence clause alone.
