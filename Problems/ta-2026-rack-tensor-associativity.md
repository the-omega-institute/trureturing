---
slug: ta-2026-rack-tensor-associativity
bibkey: ta2026glracks
doi: 10.1007/s13366-026-00864-8
url: https://arxiv.org/abs/2504.12671v4
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Quandles/PresentedQuandle.lift_unique
---

# Associativity of Ta's rack and GL-rack tensor products

## Problem

Lực Ta asks whether the ordinary tensor of Definition 6.1 is associative in Rack and GLR. This dossier addresses the associativity subquestion of §7(7), p. 23. [Version 4](https://arxiv.org/pdf/2504.12671v4#page=23) · [Preregistration #44983](https://github.com/the-omega-institute/trureturing/issues/44983)

## Motivation

Theorem 6.9 gives the tensor units. An associator would have to supply an isomorphism for every triple of objects. A related frozen quandle-presentation theorem proves uniqueness of a lift on generators, including on inverse-action terms. Here the tensor universal property supplies uniqueness from the pure tensors.

## Gap

The tensor universal property applies to maps that are homomorphic in each of two variables. For three variables, a separately homomorphic map must satisfy additional compatibility to extend to a chosen bracketing. The two bracketings can impose different conditions.

## Route

Let T be the two-element trivial quandle, D the three-element dihedral quandle, and X the extension of D by a point that acts trivially and is fixed by every translation. Restriction to pure triples embeds both Hom sets into the finite set of separately homomorphic maps from T × T × D into X. The left restriction is onto because the maps from D into X form a rack under pointwise action, allowing currying and evaluation. The separately homomorphic map that takes (1,1,d) to the adjoined point and every other (a,b,d) to d cannot extend to the right. The resulting cardinal inequality excludes even a surjective morphism from right to left. Identity unary structure preserves the tensor universal property for these inputs, including when the target has a nonidentity unary operation.

## Falsifier

Test the rack laws on X, closure of its pointwise rack of morphisms from D, and the three separate morphism laws of the proposed witness. The right extension would force the two images of a specific trivial-rack slice to be 2 and 0. The target relation s₂(0) = 1 violates the required s₂(0) = 0. A GL-rack identification also requires the unique lift into an arbitrary GL-rack target to preserve its unary operation.

## Evidence

The Lean claim asks for a bijective morphism in at least one of the two categories for these fixed bracketings. Its negation rules out both. The quotient construction and universal-property bridge supply actual tensor representatives. [Lean module](../D5/S3/FiniteGroups/Quandles/TaTensorAssociativityRefutation.lean) · [Source note](../Library/Algebra/ta2026glracks.md)

## Triage

The associativity test in §7(7) is refuted by `D5/S3/FiniteGroups/Quandles/TaTensorAssociativityRefutation.result`.

### What the settlement shows

A separately homomorphic map can fail to extend because values on a generated inner tensor no longer preserve the other factor's action. In this example that failure yields different Hom cardinalities and excludes objectwise isomorphism, so no associator exists in either ambient category. The source's medial associativity theorem concerns a different tensor. The unital nuclei part of §7(7) remains outside this settlement. [Theorem 6.7](https://arxiv.org/pdf/2504.12671v4#page=20)

## ASSUMED-UNVERIFIED

The source locator uses arXiv v4. The journal full text and the complete citing literature were unavailable in the bounded source check. [Journal record](https://doi.org/10.1007/s13366-026-00864-8)
