---
slug: michel-odonncha-basu-2026-common-anchor-prescribed-signs
bibkey: michelodonnchabasu2026spectralangles
doi: 10.48550/arXiv.2612.12926
url: https://arxiv.org/html/2612.12926v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle
  - D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle_iff_on_grid_cell
---

# Spectral angles with prescribed common-anchor edge signs

## Problem

Michel, O’Donncha and Basu ask in §6 whether the spectral-angle characterization
extends to families with sign or magnitude restrictions. For the common-anchor
family, take the directed cycle of length $N\ge2$ and distinct additional
returns $\ell_j\to1$ with $1\le\ell_j<N$. Fix a sign in $\{-1,1\}$ on every
permitted arc and allow any strictly positive magnitude. Nonedges are zero.
Decide membership of $re^{i\theta}$ in the spectrum of some such real matrix
for every $0<\theta<\pi$ and $r>0$.
[Source §6](https://arxiv.org/html/2612.12926v1#S6)
· [Common-anchor family](https://arxiv.org/html/2612.12926v1#S4.SS2)
· [Issue #42866](https://github.com/the-omega-institute/trureturing/issues/42866)

## Motivation

The exact-support classification permits arbitrary nonzero real cycle
products. Prescribing the edge signs fixes the signs of these products
and restricts their magnitudes to be positive.

## Gap

Write $q_j=N-\ell_j$, let $\sigma_j$ be the optional cycle sign and
$\sigma_N$ the spanning cycle sign. Put
$s=\sin(N\theta)$, $c=\sigma_N\cos(N\theta)$,
$b_j=\sigma_j\sin(q_j\theta)$, and
$a_j=\sigma_N\sigma_j\cos(q_j\theta)$.
The sign condition is that $s\ne0$ implies some $b_js>0$, and $s=0$ implies
all $b_j=0$ or the presence of both positive and negative $b_j$.

The strict cap requires at least one of the following.

- $s=0$ and $c>0$.
- Some $j$ satisfies $b_js>0$ and $b_j(cb_j-a_js)>0$.
- Some $j$ satisfies $b_j=0$ and $a_j<0$.
- Some $j,k$ satisfy $b_j>0>b_k$ and $-a_jb_k+a_kb_j<0$.

Together these conditions characterize realizability. On any open cell of
the grid $\{k\pi/d:1\le d\le N,\ 0\le k\le d\}$, the classification
is constant. Grid points are tested directly by the same criterion.

## Route

Fix each shift weight to its sign and each return weight to its sign
times the desired positive magnitude of its cycle product. At unit radius
the imaginary part of the determinant imposes $\sum_j b_j x_j=s$ and the
positive spanning magnitude imposes $\sum_j a_j x_j<c$. The first two
alternatives give a nonnegative feasible point strictly below the cap.
Mix it with a small amount of a positive solution of the affine equation.
The last two alternatives give a nonnegative zero-sum direction. Add a
large enough multiple to a positive solution to meet the cap.

For necessity, orient the equation so $s\ge0$. When some $b_j>0$, the
minimum $a_j/b_j$ over those indices gives a lower bound on the cost
if none of the alternatives holds. When there is no positive $b_j$,
the attainable-sum condition forces $s=0$ and every $b_j=0$. Failure
of the alternatives then gives $c\le0$ and every $a_j\ge0$, so the cost
cannot lie strictly below the cap. Sine subtraction gives sines at
frequency differences of absolute value at most $N$. Positive scaling
preserves each prescribed sign and gives every positive radius.

## Falsifier

A signed real matrix attaining an excluded angle, an allowed angle
without a signed realization, or distinct realizability answers within
one open grid cell would refute the corresponding assertion. Equality at
the cap is excluded. The empty chord set, the anchor loop and simultaneous
opposite signs are included.

## Evidence

The native cycle products and exact angle criterion are in
CommonAnchorPrescribedSignAngles. CommonAnchorPositiveMagnitudes proves
the scalar feasibility equivalence and CommonAnchorSignAngleGrid proves
constancy of the shared sign criterion. The issue records the bounded
literature search. [Literature](../Library/LinearAlgebra/michelodonnchabasu2026spectralangles.md)

## Triage

The theorem concerns the prescribed-sign, freely varying positive
magnitude common-anchor family. The zero-based Lean indexing uses
$N=n+1$, $q_j=n-j$, and a return set omitting the spanning return.
Its scalar and native endpoints include every real angle and every
positive radius.

### What the settlement shows

The determinant reduces simultaneous positivity restrictions to a single
affine equality and strict cap. A feasible point or decreasing direction
on at most two coordinates decides the cap. Sine subtraction accounts for
the complete finite angle grid, including possible coincident zeros.

## ASSUMED-UNVERIFIED

The question of separately fixed or bounded magnitudes and arbitrary
topologies remains outside this scope. Exhaustive literature coverage
and priority have not been established. The scalar equivalence and
the newly public helpers have compiled source-family registrations with
unresolved native binding certificates. The scalar and ray equation
registrations read `source.dictionary_or_proof_coordinate`; the
anchor-spectrum, branch sum, scaled-spectrum, support-data and support-scaling
registrations read `source.operand_mode`; the exact-support representation
reads `source.absent_occurrence`. These are IE-C050 readings.
The native cycle-product, spectral-angle and grid-cell registrations and
the scalar grid constancy registration have validated source bindings.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/42866) · [Audit issue](https://github.com/the-omega-institute/trureturing/issues/42886)
