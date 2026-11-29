---
slug: chammam-2026-cauchy-positivity-attainment
bibkey: chammam2026indexofpositivity
doi: null
url: https://arxiv.org/pdf/2611.33244v1#page=9
triage: theorem
motivation_gids:
  - D5/S3/Analytic/ChammamCauchyPositivity.series_cauchyPower
---

# Attainment of the Cauchy positivity bounds

## Problem

Wathek Chammam poses Question 7.5 on printed p. 9 of
*On the index of positivity of linear functionals: a complement to the Hermite case and new examples*
(2026), arXiv:2611.33244v1.

> For which functionals is the bound of Theorem 3.1 attained?

Let w be a real linear functional on ℝ[X] with w(1) = 1.
Write mₙ = w(Xⁿ) and G(w) for the ordinary formal series with
coefficient mₙ at degree n. For every real s, the Cauchy power wˢ has
formal moment series exp(s log G(w)). A functional is positive when
its value on each polynomial square is nonnegative. The positivity set
Iₚ(w) consists of the nonnegative real s for which wˢ is positive.
Its extended real supremum is J(w).

For m₁ ≠ 0, set B₁ = 2m₂/m₁² − 1. For m₁ = 0 and m₂ > 0,
set B₂ = 2m₄/m₂² − 1 − 2m₃²/m₂³. For Bᵢ > 0, classify equality
J(w) = Bᵢ in each branch. For Bᵢ ≤ 0, the uniform upper bound is
max(0, Bᵢ), and equality with the printed Bᵢ holds exactly when
Bᵢ = 0. [Fixed source](https://arxiv.org/pdf/2611.33244v1#page=9) ·
[Registered formulation](https://github.com/the-omega-institute/trureturing/issues/35990)

## Motivation

Theorem 3.1 bounds feasible positive exponents from four raw moments.
Section 6 gives attained examples. Equality asks which functionals
the low-order constraints determine. [Theorem 3.1](https://arxiv.org/pdf/2611.33244v1#page=3)

## Gap

Section 6 already proves attainment for Dirac powers and for the symmetric
two-point subfamily. Theorem 3.1(c) already gives the zero index for
m₁ = 0, m₂ ≤ 0, w ≠ δ₀. The introduction gives J(δ₀) = +∞.
Bounded searches found no exhaustive classification in the screened sources.
[Chammam](https://arxiv.org/pdf/2611.33244v1) ·
[Marcellán–Sfaxi 2023](https://doi.org/10.3390/math11081895) ·
[Sfaxi 2024](https://doi.org/10.1007/s00009-024-02636-x) ·
[Sfaxi–Marcellán 2025](https://doi.org/10.1007/s40840-025-01923-4)

## Route

Each coefficient of exp(s log G(w)) is a polynomial in s. The set Iₚ(w)
is an intersection of closed inequalities and contains zero, so its finite
supremum is feasible.

The square of X − sm₁ has value sm₁²(B₁ − s)/2 under wˢ in the
first branch. The square of X² − (m₃/m₂)X − sm₂ has value
sm₂²(B₂ − s)/2 in the second. At a positive attaining exponent s = Bᵢ
the corresponding square vanishes. If a positive functional kills q²,
varying the real scalar t in (p + tq)² forces it to kill pq for every p.
The vanishing linear and quadratic polynomials give moment recurrences.

The first endpoint is evaluation at B₁m₁. The second is the mean-zero
functional ρ(a,b) supported at the roots r₊ and r₋ given by
(a ± √(a² + 4b))/2, with a = m₃/m₂ and b = B₂m₂ > 0. The masses
at r₊ and r₋ are respectively −r₋/(r₊ − r₋) and r₊/(r₊ − r₋).
Its ordinary moment series is (1 − at)/(1 − at − bt²).
Taking the Cauchy power of each endpoint with exponent 1/Bᵢ recovers w.

Conversely, each endpoint is positive. The raw moment formulas give
Bᵢ = 1/α for every positive power α of the corresponding endpoint.
When Bᵢ ≤ 0, each positive exponent fails its square certificate and
exponent zero remains feasible.

## Falsifier

An attaining functional with positive bound and any moment different from
that of the indicated Cauchy power would falsify necessity. A parameterized
power with index different from 1/α would falsify sufficiency. A positive
feasible exponent with Bᵢ ≤ 0 would falsify the boundary result.

## Evidence

The Lean result ranges over the full normalized real linear dual of ℝ[X].
The equality criterion uses the ordinary formal moment series and the
extended real supremum of the original positivity set. The first four
raw moments determine the parameters in both branches.
`D5/S3/Analytic/ChammamCauchyPositivity.result`

## Triage

### What the settlement shows

- **Proved.** Nonzero Dirac powers exhaust equality in the first positive-bound
  branch. Positive powers of mean-zero two-point functionals, including the
  asymmetric cases, exhaust equality in the second. The bound and raw moments
  uniquely fix the parameters.
  `D5/S3/Analytic/ChammamCauchyPositivity.result`
- **Proved.** In each branch a nonpositive printed bound gives Iₚ(w) = {0}
  and J(w) = 0. The uniform bound max(0, Bᵢ) is attained throughout this
  boundary. `D5/S3/Analytic/ChammamCauchyPositivity.bound1_boundary`,
  `D5/S3/Analytic/ChammamCauchyPositivity.bound2_boundary`
- **Open.** Question 7.4 asks whether Iₚ(w) is always an interval.
  The endpoint proof uses closedness and boundedness.
  [Question 7.4](https://arxiv.org/pdf/2611.33244v1#page=9)

## ASSUMED-UNVERIFIED

The 2024 Sfaxi article is closed. The accessible abstract and preview
were checked. The full text and historical priority remain unverified.
[Sfaxi 2024](https://doi.org/10.1007/s00009-024-02636-x)
