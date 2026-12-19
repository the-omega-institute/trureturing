---
slug: marichal-2026-simplex-section-knot-interval
bibkey: marichal2026slicessections
doi: null
url: https://arxiv.org/abs/2612.27755v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Interpolation/ConcaveKernelDividedDifference
---

# Marichal Section 5(a) on the knot interval of a maximal simplex section

## Problem

Marichal v1, §5(a), p. 14, asks “Can the knot interval containing \(z^*\) be determined in terms of the \(c_k\)?” Here \(n\ge3\), the simplex is full dimensional, and \(c_0<\cdots<c_n\) are the actual dot products of its vertices with the fixed nonzero normal. The level \(z^*\) maximizes intrinsic \((n-1)\)-volume. [Section 5(a)](https://arxiv.org/html/2612.27755v1#S5.I1.ix1)

## Motivation

The section profile changes polynomial at vertex heights. A criterion at those heights can identify the correct polynomial interval without solving an equation on every interval. The frozen concave-kernel divided-difference result is related through the use of divided differences to determine signs. [Divided differences](../Blueprint/D5/S3/Analytic/Interpolation/ConcaveKernelDividedDifference.md)

## Gap

Proposition 4.8 gives an interior critical-point equation with a unique root. The location question asks for a finite criterion in the heights, including levels that equal a vertex height. [Proposition 4.8](https://arxiv.org/html/2612.27755v1#S4.Thmtheorem8) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/45611)

## Route

Write \(D_i=\prod_{r\ne i}(c_i-c_r)\). At each interior knot evaluate
\[
K_j=(-1)^n\sum_{i<j}\frac{(c_j-c_i)^{n-2}}{D_i}.
\]
A zero identifies the knot itself. Otherwise exactly one adjacent pair has positive then negative scores, and its open interval contains the maximum. Lagrange annihilation gives the right endpoint sign. Repeated Rolle and the degree-one cell slopes establish uniqueness of the zero. Equation (4.2) transfers the scalar maximum to intrinsic section volume through the positive scale \(n\|w\|_2\mathrm{Vol}_n(S)\). [Eq. (4.2)](https://arxiv.org/html/2612.27755v1#S4.E2)

## Falsifier

A strict height vector with a score of the wrong sign, an interior zero away from the maximizing level, or more than one adjacent positive-to-negative pair would contradict the criterion. At the two outer knots the scalar derivative is zero because the profile vanishes on the exterior rays. The decision uses interior knots for exact hits.

## Evidence

For heights \((0,1,2,3,4)\) the interior scores are \((1/24,0,-1/24)\). For the source's heights \((0,1,2,3,5,11)\) the scores are \((1/330,31/2640,1/2970,-1/220)\) and give the interval \((3,5)\). Lean proves the derivative identity at every real level, the reduction to the finite knot scores, the unique strict global maximum, and the exact sign and decision rule. [Lean statement](../D5/S3/Geometry/SimplexSections/KnotDecision.lean)

## Triage

The scalar theorem supplies the exact decision. Marichal's equation gives its application to the fixed-direction geometry in §5(a). Distinctness and dimension at least three are the hypotheses used here. [Source locator](../Library/Convexity/marichal2026slicessections.md)

## ASSUMED-UNVERIFIED

The geometric equality between the intrinsic volume of \(S\cap\{x:w\cdot x=z\}\) and \(n\|w\|_2\mathrm{Vol}_n(S)\) times the signed left-truncated-power profile is supplied by the literature. The Lean theorem verifies the scalar conclusion. The attainable-rank classification is outside this criterion. [Eq. (4.2)](https://arxiv.org/html/2612.27755v1#S4.E2)
