---
slug: mesyan-2026-question-33-prime-characteristic-reconstruction
bibkey: mesyan2026quantales
doi: 10.48550/arXiv.2611.31109
url: https://arxiv.org/abs/2611.31109v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/ResidueRings/MesyanPrimeQuantale.classify_prime
---

# Prime-characteristic reconstruction in Mesyan's Question 33

## Problem

Mesyan asks, “Does the statement in Theorem 32(2) hold for unital rings having
prime characteristics other than 2?” Theorem 32(2) assumes that the two rings
have the same characteristic, namely two. The prime-characteristic
classification asks when there is an isomorphism between the quantales of
additive submonoids of two associative unital rings of prime characteristics
\(p\) and \(q\). The second sentence asks for a classification across arbitrary
unital rings.
[Question 33](https://arxiv.org/html/2611.31109v1#Thmtheorem33) · [Theorem 32](https://arxiv.org/html/2611.31109v1#Thmtheorem32) · [Preregistration #35458](https://github.com/the-omega-institute/trureturing/issues/35458)

## Motivation

The quantale retains the inclusion order and products of additive submonoids.
Reconstruction asks whether this information determines the original addition
and ordered multiplication up to ring isomorphism.

## Gap

Proposition 11(3) gives the same two-element quantale for all prime fields.
Theorem 32(2) gives reconstruction at characteristic two. The remaining
prime-characteristic question asks for reconstruction at every common prime and
for an account of all collisions when the primes differ.
[Proposition 11](https://arxiv.org/html/2611.31109v1#Thmtheorem11) · [Theorem 32](https://arxiv.org/html/2611.31109v1#Thmtheorem32)

## Route

Identify the additive submonoids with prime-field subspaces. The join of two
distinct atoms has \(p+1\) atoms, which determines the prime outside dimension
one. This count is also the rank-two case of Mathlib's
`Projectivization.card_of_finrank`, via the identification of projective points
with atoms.
[Pinned Mathlib statement](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Projectivization/Cardinality.lean#L105)

The original issue proposed two witnesses used in the proofs. In dimension two,
zero products of atoms and square-zero atoms distinguish the field, split
algebra, and dual numbers. The classification uses matching signatures to
obtain a ring isomorphism. In rank at least three, preservation of directions
in an affine chart gives an additive, prime-field linear lift on every
singleton span. The reconstruction theorem uses this lift to transport product
spans. Normalizing at one and comparing the image spans of linear maps recovers
ordered multiplication.

## Falsifier

A pair of prime-characteristic rings with isomorphic quantales, no ring
isomorphism, and at least one ring that is not a prime field would refute
necessity. Conversely, a ring isomorphism transports every additive submonoid
and its products, and any two prime fields have the two-element quantale.

## Evidence

`classify_prime` expresses quantale isomorphism as an `OrderIso` of
`AddSubmonoid` lattices preserving the product of Definition 4. The right-hand
side is the existence of a `RingEquiv` between the rings or of ring
equivalences with their respective prime fields. An order isomorphism preserves
arbitrary joins, and the least additive submonoid containing the ordered
products consists of their positive finite sums. The hypotheses allow
noncommutative rings and infinite rank.
[Definition 4](https://arxiv.org/html/2611.31109v1#Thmtheorem4)

The original issue paraphrased the question and recorded the proposed
witnesses. The verbatim quotation first appeared in the visible issue history
after an edit recording the Lean check. This dossier records the motivation
and scope of the ordinary theorem publication under `escape-witness`.
[Issue #35458](https://github.com/the-omega-institute/trureturing/issues/35458) · [PR #35530](https://github.com/the-omega-institute/trureturing/pull/35530)

The §3.9 escape audit awaits a compiled registration and source binding for
the product of two source submonoids. The preregistration records the
dependent-family template and the missing evidence.
[Escape audit in #35458](https://github.com/the-omega-institute/trureturing/issues/35458#escape-audit)

The §3.9 audit for `ringEquiv_of_submodule_iso` remains incomplete. Lean checked
the dependent-family proof with the lifted \(\mathbb F_3^3\) shear. The scoped
report recorded `declared_unresolved` because source binding could not capture
the `Fact p.Prime` proof required by the original submodule types.
[Source-binding evidence in #35458](https://github.com/the-omega-institute/trureturing/issues/35458#issuecomment-7245649753)

## Triage

### Scope of the theorem

- At a common prime, `classify_prime` gives reconstruction, including at every
  odd prime asked about in the first clause. With distinct primes it gives
  precisely the collisions between prime fields. For instance, the two-element
  quantales of \(\mathbb F_3\) and \(\mathbb F_5\) are isomorphic by Proposition 11(3).
- The rank-two proof gives existence of a ring isomorphism. In rank at least
  three, it constructs a ring isomorphism inducing the specified quantale
  isomorphism.
- The second clause for arbitrary unital rings lies outside the theorem's scope.

## ASSUMED-UNVERIFIED

Worldwide priority outside the bounded literature search in preregistration
remains unverified.
[Preregistration and literature scope](https://github.com/the-omega-institute/trureturing/issues/35458)
