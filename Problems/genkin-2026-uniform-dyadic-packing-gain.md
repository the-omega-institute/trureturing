---
slug: genkin-2026-uniform-dyadic-packing-gain
bibkey: genkin2026unique
doi: 10.48550/arXiv.2612.19109
url: https://arxiv.org/abs/2612.19109v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction
---

# Genkin’s uniform dyadic packing gain

## Problem

In §9, Genkin asks whether “the largest P with P − P ⊆ Dₙ⁽²⁾ has size at least (1 + ε)2ⁿ⁻¹ for all n”. The preceding sentence specifies a constant ε > 0. The packing model is the integer zero-sum lattice of §6, with Dₙ⁽²⁾ the union of the nonnegative dyadic dilates of Dₙ. [§9, p. 10](https://arxiv.org/pdf/2612.19109v1#page=10) · [§6, p. 5](https://arxiv.org/pdf/2612.19109v1#page=5)

## Motivation

Lemma 13 turns the size of a feasible packing into a group-order lower bound by proving injectivity into an odd-order group with a unique multiset sums family. The frozen Banakh–Ravsky construction gives a separate example of using exact cardinality in a finite additive setting. [Lemma 13](https://arxiv.org/pdf/2612.19109v1#page=5)

## Gap

The positive claim asks for a real ε > 0 such that for every integer n ≥ 1 there exists a feasible P in dimension n with cardinality at least (1 + ε)2ⁿ⁻¹. The witness may depend on n and ε. Feasibility means that every point has zero coordinate sum and every ordered pair has a difference in Dₙ⁽²⁾. The formulation uses arbitrary sets, with cardinality justified by the uniform finiteness proof. The finite integer bound and the empty packing give a largest attainable cardinality in every positive dimension.

## Route

Translate and divide out a common power of two to normalize a finite packing. Bound repeated primary and secondary parity labels using coordinate witnesses and a stars-and-bars count. The exterior-point estimate controls exceptions to concentration in secondary parity. The two-center estimate bounds the remaining intersection by a binary midpoint count. Splitting according to the sizes of the primary classes gives a bound of 2ⁿ⁻¹ + 225n⁸(9999/5000)ⁿ for every finite witness. An infinite feasible set would have a finite subset with cardinality one above the uniform integer cap. The ratio of the error bound to 2ⁿ⁻¹ tends to zero.

## Falsifier

A feasible packing above the quantitative bound, or a dimension and finite subset whose cardinality violates the integer cap, would falsify the proof. The exact refutation also requires the upper bound to be strict for all feasible P at a single positive dimension chosen from ε. An estimate only along dimensions depending on P would leave this step unproved.

## Evidence

`D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.finite_and_ncard_le` supplies finiteness and the explicit bound for arbitrary feasible sets. `eventually_ncard_set_lt_mul` gives a common dimension threshold for a fixed ε. The literal Lean refutation `not_uniform_packing_gain : ¬ UniformPackingGain` selects a dimension where the strict upper bound contradicts the proposed lower bound. The three declarations use pinned Mathlib.

## Triage

### What the settlement shows

The asymptotic packing question has a negative answer. In every sufficiently large dimension all feasible packings fall below the threshold for any given constant ε > 0. The explicit error is exponentially smaller than 2ⁿ⁻¹ up to a polynomial factor. In dimension n ≥ 4 the separate uniform construction has 2ⁿ⁻¹ + 2n − 1 points, so the ratio of the largest feasible cardinality to 2ⁿ⁻¹ tends to one. The finite dimension-six improvement belongs to its own dossier. Genkin’s group-order conjectures remain separate from this packing claim.

## ASSUMED-UNVERIFIED

The pinned paper and checked #45211 proof sources establish the statement and its proof route. Publication priority and the current external literature status have yet to be independently verified. The §3.9 registrations for the asymptotic module require exact source realizations and binding evidence. [Task #45211](https://github.com/the-omega-institute/trureturing/issues/45211)
