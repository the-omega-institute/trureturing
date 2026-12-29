---
slug: interval-parking-adjacent-cutoffs
bibkey: celano2025intervalparking
doi: 10.48550/arXiv.2507.07243
url: https://arxiv.org/abs/2507.07243v2
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/UnitIntervalParkingFoata.parkStep_spec
---

## Problem

[Problem 6.4 of arXiv:2507.07243v2](https://arxiv.org/html/2507.07243v2#S6.Thmtheorem4)
asks to count $L$-interval parking functions in terms of the classes at adjacent
cutoffs $L\pm1$. We count preference lists of length $n$ from $1$ through $n$.
Each car uses the first vacant space at or above its preference, and all final
spaces must lie in that interval. Let $f_L(n)$ be the number of such lists for
which every displacement is at most $L$. The target is a computation of
$f_{L+1}$ from $f_L$ and of $f_L$ from $f_{L+1}$, for every nonnegative $L$.

## Motivation

The frozen parking model already proves the exact least-vacant-spot rule.
Applying it to a lot with one persistent vacancy makes the two sides
independent. That structure supplies a short recurrence before any
formal-series manipulation.

## Gap

Equation (8) of the fixed paper gives a sum over all permutations of the
cars. Problem 6.4 asks directly for a relation between the adjacent cutoff
counts. At the low cutoffs the paper supplies specific enumerations.

## Route

The last car's final position $a+1$ stays vacant until its arrival. The
previous cars partition into successful smaller runs of sizes $a$ and
$n-a$. A mask with $a$ left selections orders the two arrival lists;
its inverse recovers the mask and both lists by their strict sides.
The last car has $\min(a+1,L+1)$ possible preferences, so
$$
f_L(n+1)=\sum_{a=0}^{n}\binom na\min(a+1,L+1)f_L(a)f_L(n-a).
$$
The physical parking class is the existing successful-parking predicate
with the pairwise displacement check.

Let $F_L=\sum_n f_L(n)z^n/n!$ and $G_L=1/F_L$. Let
$P_j(F)=\sum_{k<j}(j-k)[z^k]F\,z^k$.
For degrees below $L+1$, $F_L$ and $F_{L+1}$ have the same coefficients.
With $S=P_{L+1}-P_L$ computed from the supplied series and
$H=G_{L+1}-G_L$, the recurrence implies two linear equations
$$H'=P_{L+1}H+S G_L-1,\qquad H'=P_L H+S G_{L+1}-1.$$
Each has the unique constant-zero solution. Inverting $G_L+H$ gives
$F_{L+1}$ and inverting $G_{L+1}-H$ gives $F_L$.
The target theorem makes both reconstructions exact.

## Falsifier

A failure of the last-car equivalence, a coefficient mismatch in the
forward or reverse relation, or a second constant-zero solution to either
linear equation would invalidate the route.

## Evidence

The [research issue and proof](https://github.com/the-omega-institute/trureturing/issues/48025)
give the all-order argument. Direct enumeration and exact coefficient
arithmetic agree on both transforms. The 312 coefficient checks include the
empty case and the cutoff transition from zero to one. The full local
Lean proof compiled and replayed with only the standard three axioms.
[Proof verification](https://github.com/the-omega-institute/trureturing/issues/48025#issuecomment-8188460972)

## Triage

`theorem`. The two directions apply to every adjacent pair of cutoffs.
The maximum-displacement unimodality conjecture is a separate question.

## ASSUMED-UNVERIFIED

Literature completeness, novelty and priority remain unverified.
