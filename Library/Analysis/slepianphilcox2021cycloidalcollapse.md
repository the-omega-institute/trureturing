---
bibkey: slepianphilcox2021cycloidalcollapse
authors: Zachary Slepian; Oliver H. E. Philcox
year: 2021
title: "A Uniform Spherical Goat (Problem): Explicit Solution for Homologous Collapse's Radial Evolution in Time"
doi: null
url: https://arxiv.org/abs/2103.09823v2
claim: Equation (2) gives the cycloidal trajectory of spherical Newtonian collapse from rest, with the initial state and collapse at the two ends of its parameter interval.
strata_touched: []
license: citation-only
triage: anchor
---

# Dimensionless cycloidal time and radius

## Verified locator

Section 1, page 1, equation (2) gives the radius ratio as `cos² θ` and
the elapsed time fraction as `(2θ + sin(2θ))/π`. The release and collapse
values are `θ = 0` and `θ = π/2`. [arXiv v2](https://arxiv.org/abs/2103.09823v2) ·
[Source PDF, page 1](https://arxiv.org/pdf/2103.09823v2#page=1)

## Correspondence with the radial Kepler model

Setting `η = 2θ` gives the dimensionless parametrization used in
Quantum Geometry §24.6. In the Lean model the positive common scale
cancels after division by the release radius and the terminal time.

The elimination theorem obtains the remaining time from the radius
by taking the complementary half-angle. The weighted series and sharp
truncation bounds are analytic consequences developed in the Lean
module. The paper instead solves for the angle as a function of time
using a contour integral. [Quantum Geometry §24.6](https://github.com/the-omega-institute/trureturing-books/blob/b0b51b62460dd14c84952b2b8473cffc038ec0e7/books/quantum-geometry/en/ch24-s06-inverse-series-and-kepler.md#ex-dottie-free-fall)
