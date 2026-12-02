---
slug: militaru-2026-question-2-rack-automorphism-groups
bibkey: militaru2026rackautomorphism
doi: 10.48550/arXiv.2612.01235
url: https://arxiv.org/abs/2612.01235v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.result
---

# Militaru Question 2 on full rack automorphism groups

## Problem

Section 4, Question 2 asks

> Is every finite group with trivial center the automorphism group of a finite rack, or of a finite quandle?

In Section 1 the right translation by y is x ↦ x ◁ y. It is bijective
and preserves the operation. A quandle also requires x ◁ x = x.
[D5/L/FiniteGroups/militaru2026rackautomorphism](../Library/FiniteGroups/militaru2026rackautomorphism.md)

## Motivation

The question asks about the full group of operation-preserving permutations.
For each finite centerless group the two realization alternatives allow an
arbitrary finite carrier and an arbitrary rack or quandle structure on it.
[Preregistration #38507](https://github.com/the-omega-institute/trureturing/issues/38507)

## Gap

The versioned paper leaves the centerless case open. The paper, the exact
identifier and question searches in the protected repository, and the
Crossref title search yielded no earlier settlement. Publication priority
remains unverified.
[Section 4](https://arxiv.org/html/2612.01235v1#S4)

## Route

Let F be the field of sixteen elements. Use the product
(v,z)(w,t) = (v+w,z+t+vw²) on F × F. A cyclic group of order five acts by
(v,z) ↦ (λv,λ³z), where λ has order five. The semidirect product G has
order 1280 and trivial center. Its automorphism α fixes the complement
and adds v⁸ to the second coordinate. It is class-preserving and outer.

In a rack, use a representative of each full automorphism orbit to obtain
its stabilizer H and right translation c. The subgroup H is
self-normalizing in C_G(c). For c different from the identity, C_G(c) is
a finite prime-power group and the normalizer condition gives H = C_G(c).
For c equal to the identity, a self-normalizing H contains a conjugate
of the complement. The subgroups containing the complement are the
complement itself, the subgroup with zero first field coordinate and G.
The automorphism α fixes each of those subgroups. These two cases give
simultaneous conjugacy of (α(H), α(c)) with (H,c).

On the orbit of a, choose t realizing this simultaneous conjugacy and
send g·a to α(g)t·a. These orbitwise permutations together intertwine
the action and the right translations, hence form a rack automorphism.
As a member of the full automorphism group it would induce α by
conjugation, contradicting outerness.

## Falsifier

The construction requires a finite centerless G, an outer α and simultaneous
conjugacy for every admissible stabilizer and translation pair. An admissible
pair whose image fails simultaneous conjugacy would break the orbitwise
construction. Lean proves these properties for the displayed group.

## Evidence

`Militaru.result` has type `¬ Militaru.claim`. A rack choice is a type X, an
instance value of `Rack X`, a proof of `Finite X` and a nonempty type
of multiplicative equivalences with the full automorphism group. The
quandle choice keeps the same data with an instance value of `Quandle X`.
The concrete theorem used in the proof is universe-polymorphic in X.
It excludes all rack carriers, including infinite ones.
[Lean](../D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.lean)

## ASSUMED-UNVERIFIED

The bounded literature search leaves exhaustive source coverage and publication
priority unverified. The Lean argument assumes neither.

## Triage

The same group refutes both alternatives. The proof identifies a general
obstruction through an outer automorphism preserving simultaneous conjugacy
of all admissible pairs. The least order of a finite centerless counterexample
remains open here.
