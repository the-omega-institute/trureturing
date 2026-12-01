---
slug: crown-order-polytope-ehrhart-nonnegativity
bibkey: lundstrom2025crown
doi: 10.48550/arXiv.2504.05123
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/CrownOrderPolytope
---

# Polygon face-lattice order polytopes and Ehrhart nonnegativity

## Problem

Lundström and Saud Maia Leite ask whether every coefficient of the ordinary Ehrhart polynomial of $\mathcal O(\mathcal L(P_n))$ is nonnegative for every polygon $P_n$ with $n\ge3$. The full face lattice $\mathcal L(P_n)$ includes the empty and whole faces. The coefficient of $t$ for the 13-gon is $-298495711/35302608$, so the universal statement is false. [Original v1 Question 6.4, p. 22](https://arxiv.org/pdf/2504.05123v1#page=22) · [Journal Question 6.4, printed p. 22](https://aaltodoc.aalto.fi/bitstreams/60f3b401-6e20-4160-9e07-3fc8d95a545e/download#page=23) · [Latest arXiv v5 Question 6.5, p. 33](https://arxiv.org/html/2504.05123v5#S6.Thmthm5)

## Motivation

The frozen crown-order-polytope module models the incidence order on vertices and edges. Adjoining a least and greatest element gives the full face lattice. All convex 13-gons have isomorphic face lattices, so the witness applies to every such polygon.

## Gap

The source gives $[t]\Omega_{\mathcal L(P_7)}(t)=-3/1430$ for the unshifted order polynomial. The ordinary Ehrhart polynomial is $\Omega_{\mathcal L(P_7)}(t+1)$ and has linear coefficient $1523/180$. ArXiv v1–v3 and the journal present the Ehrhart question as open. Versions v4–v5 renumber it to Question 6.5 and still present it as open. Published positivity for circular fences applies to the vertex–edge crown before the empty and full faces are added. [arXiv version history](https://arxiv.org/abs/2504.05123) · [Ferroni–Morales–Panova, v3 Theorem 7.7 and Example 7.8](https://arxiv.org/html/2503.16403v3#S7.Thmtheorem7)

## Route

Fixing the labels on the empty and full faces reduces the count to a closed walk around the 13-cycle. For an interval of $m$ available labels the count is $\operatorname{tr}(M_m^{13})$ for $M_m(i,j)=\min(i,j)$. Two inclusive prefix sums count all choices of extreme labels. The order polytope is integral and has dimension 28, so 29 values determine the coefficient. A determinant and Newton interpolation give the same rational as separate vertex–edge transitions and Lagrange interpolation. [Proof and integer certificate](../Library/Combinatorics/lundstrom2025crown.md#the-13-gon-counterexample-to-polygon-face-lattice-ehrhart-nonnegativity)

## Falsifier

A labeling count that violates the actual weak face inequalities, a shift other than $t+1$ in the order-polynomial argument, or disagreement on the exact coefficient between the two calculations would invalidate the certificate.

## Evidence

The public forecast concerned the existence of $3\le n\le96,\ 0\le j\le2n+2$ with a strictly negative ordinary Ehrhart coefficient, certified by two independently derived exact calculations. The registered probabilities were $0.65$ and $0.30$. The two calculations give $-298495711/35302608$ at $(13,1)$, which certifies the event. [Issue #37408](https://github.com/the-omega-institute/trureturing/issues/37408) · [Registered forecast and exact criterion](https://github.com/the-omega-institute/trureturing/issues/37408#issuecomment-7306889335) · [Integer certificate](../Library/Combinatorics/lundstrom2025crown.md#two-exact-calculations)

## Triage

A single 13-gon settles the stated universal assertion. The proof certificate covers that polygon.

## ASSUMED-UNVERIFIED

The bounded literature check leaves worldwide priority undetermined. The earlier Lean check verifies the arithmetic on supplied samples. The separate scratch theorem `CrownHart.polygon13_counterexample` checks the degree bound, the full lattice-point count at every natural dilation of the explicit face poset, and the negative coefficient. The written proof supplies the identification with the geometric face lattice. [Verification scope](../Library/Combinatorics/lundstrom2025crown.md#two-exact-calculations)
