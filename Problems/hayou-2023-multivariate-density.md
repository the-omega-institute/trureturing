---
slug: hayou-2023-multivariate-density
bibkey: hayou2023rhnetworks
doi: 10.48550/arXiv.2309.09171
url: https://arxiv.org/pdf/2309.09171v1#page=4
triage: theorem
motivation_gids:
  - D5/S3/Analysis/HayouDensityRefutation.density_refuted
---

# Hayou’s necessary condition for multivariate density

## Problem

Soufiane Hayou asks in §3.1, printed p. 4, under “Open problem: The necessary condition for d ≥ 2”:

> Proving that RH implies the density of N_d in L₂(I_d) is challenging.

Here I_d is the open unit cube with Lebesgue measure and L² is real.
The network class uses a common finite width m ≥ 1, all real cᵢⱼ, all
βᵢⱼ in (0,1), and the single constraint ∑ⱼ ∑ᵢ cᵢⱼβᵢⱼ = 0. The output
is ∑ⱼ ∑ᵢ cᵢⱼρ(βᵢⱼ/xⱼ), with ρ(t) = t − ⌊t⌋. The formal claim
quantifies over every natural d ≥ 2 and asks for density in the whole L²
space under classical RH. [§2.1, printed p. 2](https://arxiv.org/pdf/2309.09171v1#page=2) · [§§3–3.1, printed p. 4](https://arxiv.org/pdf/2309.09171v1#page=4)

## Motivation

The one-dimensional Nyman–Beurling criterion motivates the multivariate
question. Corollary 3 asks for density as a sufficient premise for
nonvanishing in the open right half-plane Re(s) > 1/2. Section 3.1 asks
for the converse implication from RH to full-space density.
[Theorem 1](https://arxiv.org/pdf/2309.09171v1#page=3) · [Corollary 3 and §3.1](https://arxiv.org/pdf/2309.09171v1#page=4)

## Gap

The preregistration records a bounded literature screen of the exact
question, arXiv title and author, related density and additive-obstruction
queries, public DataCite records and repository issues and PRs. No prior
settlement was located in that scope. [Preregistration #44373](https://github.com/the-omega-institute/trureturing/issues/44373)

## Route

In each dimension d ≥ 2 take h(x) = (x₁ − 1/2)(x₂ − 1/2). Every
coordinate-only summand pairs to zero with h by integration in a
different coordinate. The squared norm of h is 1/144. Thus the squared
distance from h to a network f is 1/144 + ‖f‖₂². The zero network is
admissible and attains distance 1/12.

The candidate’s final proof uses the frozen theorem
`riemannHypothesis : RiemannHypothesis` to supply the antecedent of
the proposed implication. Applying the implication at d = 2 would
give density in that dimension, which the separation excludes.
[Frozen theorem](https://github.com/the-omega-institute/trureturing/blob/dev/D5/S3/Zeros/GRH.lean#L18) · [Frozen record](https://github.com/the-omega-institute/trureturing/blob/dev/Golden/Frozen/state/D5/S3/Zeros/GRH.lean.json)

## Falsifier

An admissible network with nonzero inner product against h would
invalidate the orthogonality argument. The ball about h of radius
1/12 supplies the obstruction to full-space density. Approximation of
the constant one is a separate target.

## Evidence

The proposed Analysis module uses the exact network class and proves
the minimum-distance and non-density statements privately for all
d ≥ 2. It uses those proofs in the designated refutation
`density_refuted : ¬ densityClaim`. The combined publication candidate
awaits Lean elaboration, a current scoped report and Scribe validation.

## Triage

The candidate addresses the RH-to-density implication in §3.1.
The separation applies to the original additive class throughout the
multivariate range in the question.

## ASSUMED-UNVERIFIED

Full forward-citation coverage and publication priority remain unverified.
