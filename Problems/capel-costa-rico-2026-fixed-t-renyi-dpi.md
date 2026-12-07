---
slug: capel-costa-rico-2026-fixed-t-renyi-dpi
bibkey: capelcostarico2026geodesic
doi: null
url: https://arxiv.org/abs/2608.15833v1
triage: wall
motivation_gids:
  - D5/S3/Quantum/Information/GeodesicCMI/CapelCostaRicoGeodesicModular
---

# Fixed-t geodesic Rényi DPI above order two

## Problem

Capel and Costa Rico, arXiv:2608.15833v1, Section 12 Open question 2 asks
whether the geodesic Rényi divergence can satisfy data processing at a fixed
nontrivial interpolation parameter for orders \(\alpha>2\), or whether a
sharp obstruction rules out the range. Their operator-convex theorem settles
orders through two but not this power family.

The exact target is a channel counterexample for every fixed
\(\alpha>2\) and \(t\in[0,1]\). Issue [#1013](https://github.com/the-omega-institute/trureturing-requests/issues/1013)
pre-registers the claim and the 4-to-2 partial-trace route.

## Motivation

A single channel between fixed dimensions tests the exact data-processing
boundary across all orders and interpolation parameters in the power family.

## Gap

Corollary 6.3 covers orders through two. Theorem 5.3 studies the dependence
on the interpolation parameter for a fixed state pair. The full generator
classification remains open.

## Route

Set $\beta=\alpha-1$, $f(u)=u^{-\beta}$, $X_R=\operatorname{diag}(1,R)$ and
$H=\begin{pmatrix}1&1\\1&c\end{pmatrix}$. Take a faithful state $\rho$
approaching the projector onto $(x,1)$, with
$x=-2/((1+\beta)R)$, and choose $c$ so $\operatorname{Tr}(\rho^t H)=0$.
Set $s=\operatorname{Tr}(\rho^t X_R)$ and
$\sigma_\varepsilon=s^{-1}\rho^{t/2}(X_R+\varepsilon H)\rho^{t/2}$.
The rescaled second divided-difference contraction tends to
$(1-\beta)/(1+\beta)<0$ as $R$ grows. The faithful approximation then
preserves the sign of the curvature. Apply the common-flag identity to
the two opposite perturbations and erase the flag by partial trace.

## Falsifier

This construction requires a strict positive midpoint gap for the power
functional on the normalized slice and the same strict increase under the
partial trace.

## Evidence

The complete analytic derivation and audit are in the formalization request.
Local suppliers are the geodesic modular action and the partial-trace
identities. [Request #1013](https://github.com/the-omega-institute/trureturing-requests/issues/1013)

## Triage

The analytic proof answers the power-family clause of Open problem 2 for
finite-dimensional channels. The fixed partial trace takes dimension four
to dimension two. For $t<1$ a binary preparation channel already gives
a qubit-to-qubit violation. At $t=1$ scalar convexity and the chord over
the two eigenvalues of the input relative matrix give data processing for
positive trace-preserving maps with qubit input. The input states in the
partial-trace construction may depend on both parameters.

## ASSUMED-UNVERIFIED

The all-parameter counterexample awaits Lean verification.
