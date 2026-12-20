---
slug: kasyanov-2026-compact-modulus-reflexivity
bibkey: kasyanov2026compactmoduli
doi: 10.48550/arXiv.2612.25675
url: https://arxiv.org/html/2612.25675v1#Thmproblem1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Measures/L1UniformIntegrableWeak
---

# Reflexivity and compact moduli of continuity

## Problem

Kasyanov asks which real Banach spaces have the following property.
Every map from the space into its continuous dual that sends weakly
convergent sequences to norm-convergent image sequences admits a compact
modulus of continuity. Problem 1 asks whether reflexivity is necessary
and asks for the outcome on c₀ and L¹(0,1). The original question also cites the negative result for infinite-dimensional Schur spaces (Example 5.1) and the weak-star analogue for duals of separable spaces (Remark 5.2). The property considered here uses the weak topology on the original real Banach space and the norm topology on its dual, with no bounded-image hypothesis.
[Problem 1](https://arxiv.org/html/2612.25675v1#Thmproblem1)

## Motivation

Theorem 3.4 supplies sufficiency under reflexivity. Definition 2.9
requires a single compact seminorm $p$ and, on each closed ball of
positive radius, a finite nondecreasing modulus $\omega_R$ with
$\omega_R(0)=\lim_{t\downarrow0}\omega_R(t)=0$. The extended supremum over
the $p$-unit ball must satisfy
$p^*(Au-Av)\le\omega_R(p(u-v))$. Definition 2.2 makes $p$ compact when it
is bounded by a multiple of the norm and yields a $p$-Cauchy subsequence
of every norm-bounded sequence.
[Definition 2.2](https://arxiv.org/html/2612.25675v1#S2.Thmtheorem2) · [Definition 2.9](https://arxiv.org/html/2612.25675v1#S2.Thmtheorem9) · [Theorem 3.4](https://arxiv.org/html/2612.25675v1#S3.Thmtheorem4)

On finite measure spaces, uniform integrability of a real L¹ sequence
gives a weakly convergent subsequence. The dyadic tests use the difference
between this hypothesis and boundedness of the L¹ norms alone.
[Weak subsequences under uniform integrability](../Blueprint/D5/S3/Topology/Measures/L1UniformIntegrableWeak.md)

## Gap

An estimate with a norm-continuous seminorm and a finite nondecreasing
modulus bounds the evaluation of $Au-A0$ against a fixed test vector as
$u$ ranges over the unit ball. The required obstruction must make a
fixed evaluation unbounded on that ball while preserving weak-to-norm
continuity at each point.

## Route

For unit-ball vectors $u_m$, use functionals $f_j$ with
$f_j(u_m)\ge\delta>0$ for $j\le m$ and $f_j(u_m)=0$ for $j>m$.
A functional $g$ vanishes at all $u_m$ and every point in its kernel
has some $f_j(x)<\delta$. With $\rho(t)=\min(1,\max(0,2t/\delta-1))$, set

$$
W(x)=|g(x)|+\sum_{j\ge 0}2^{-j-1}(1-\rho(f_j(x))),\qquad
A(x)=(W(x)^{-1}-1)\frac{f_0}{f_0(u_0)}.
$$

The series converges uniformly for the weak topology and the detecting
condition gives $W(x)>0$. On test vectors $W(u_m)=2^{-m-1}$. Thus
$(Au_m-A0)(u_0)=2^{m+1}-1$.

The two explicit models take $g=0$ and $\delta=1$. The test vectors on
c₀ are prefixes of ones. On L¹(0,1) they are the normalized indicators of
$[2^{-m-1},2^{-m})$, and $f_j$ integrates over $(0,2^{-j})$. Coordinate
decay and absolute continuity of the integral give the detecting condition.

For the explicit general construction, choose a norm-one bidual point separated in norm
from the canonical image. Extend its restriction to each finite
annihilator by Hahn–Banach. The difference factors through a finite
coordinate space and therefore belongs to the canonical image. This
bounds the restriction norm from below. Finite-coordinate separation
supplies the unit-ball vectors, and the weak-star compact dual ball
supplies $g$ as a cluster point of the functionals.

## Falsifier

A nonreflexive space with the universal property would give a compact
modulus for its triangular operator. At radius one the modulus would
give a uniform bound $\omega_1(C)p(u_0)$ for the computed evaluation,
where $p\le C\|\cdot\|$. The evaluations exceed every such bound.

## Evidence

The Lean proof uses the extended dual seminorm and proves its
finite-bound equivalence with the pointwise inequality, including the kernel of the seminorm. Kasyanov’s Lemma 2.4(a) supplies the published homogeneous forward bound for continuous seminorms. The named
models use Mathlib's vanishing-at-infinity continuous maps and actual
Lebesgue $L^1$ classes. The general necessity theorem uses surjectivity
of the canonical continuous bidual inclusion.
[Lemma 2.4(a)](https://arxiv.org/html/2612.25675v1#S2.Thmtheorem4) · [Common obstruction](../D5/S3/Analysis/CompactModulus/Obstruction.lean) · [Named models](../D5/S3/Analysis/CompactModulus/NamedExamples.lean) · [Necessity](../D5/S3/Analysis/CompactModulus/Reflexivity.lean)

## Triage

### What the settlement shows

Exactly the real reflexive Banach spaces have the requested property.
The formalized necessary direction combines with the published sufficient
direction. The two named maps are continuous for the full weak topology
and fail the modulus estimate on the closed unit ball for every
norm-continuous seminorm. The obstruction uses unbounded image on that
ball, as permitted by Problem 1. In each named case the exhibited map
and the implication `not_universal_of_no_unit_ball_estimate` give the
negation of the universal property.
[Theorem 3.4](https://arxiv.org/html/2612.25675v1#S3.Thmtheorem4)

Paúl's Proposition and Theorem 3 on p. 457 supply a direct antecedent.
For a real Banach space, the weak-star compact dual unit ball generates
the norm by Hahn–Banach, the space is quasi-complete, and its primal
closed unit ball is bounded and weakly closed. If all weakly continuous
real functions on the whole space were bounded on this ball, the
Proposition would give weak relative partial compactness and Theorem 3
would give weak compactness, hence reflexivity. Contraposition yields a
weakly continuous scalar function $h$ unbounded on the closed unit ball
of every nonreflexive real Banach space. The Proposition itself uses the
reciprocal of a uniformly convergent series.

Fix $\eta\ne0$ in the continuous dual and choose $w$ with $\eta(w)=1$.
The map $A(x)=h(x)\eta$ is weakly continuous into the dual norm topology.
Any finite monotone modulus estimate with $p\le C\|\cdot\|$ on the
unit ball would imply $|h(x)-h(0)|\le\omega_1(C)p(w)$ by Kasyanov's
Lemma 2.4(a), contradicting unboundedness. Combining this consequence of
Paúl with Kasyanov's published sufficiency yields the classification.

Gabriyelyan's Lemma 2.5 gives the related obstruction for sequences
equivalent to the ℓ¹ unit basis. The formal contribution consists of the
finite-cap equivalence, explicit triangular and dyadic constructions and
the Banach-space proof using a triangular array and weak-star detector.
Admission is based on these mathematical witnesses.
[Paúl, p. 457](../Library/Analysis/paul1989weakcompactness.md) · [Gabriyelyan, Lemma 2.5](../Library/Analysis/gabriyelyan2018schur.md)

## ASSUMED-UNVERIFIED

The sufficient direction is a citation to Kasyanov's Theorem 3.4.
Its Lean formalization remains outside the compiled scope. Publication priority for the particular constructions has not been established.
[Theorem 3.4](https://arxiv.org/html/2612.25675v1#S3.Thmtheorem4) · [Issue #45637](https://github.com/the-omega-institute/trureturing/issues/45637)
