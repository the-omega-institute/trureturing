---
slug: grinberg-mao-2024-k-product-necklaces
bibkey: grinbergmao2024identityproduct
doi: 10.48550/arXiv.2405.08937
url: https://arxiv.org/abs/2405.08937
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/GroupWords/IdentityProductBracelets.card_orbits
---

# Homogeneous classes for Grinberg–Mao K-product necklaces

## Problem

Darij Grinberg and Peter Mao ask the following question. For a finite group G, a positive integer n and a conjugation-closed subset K
of G, a K-product necklace is a cyclic rotation orbit of length-n words
whose ordered product lies in K. The final paragraph of §8 asks whether the
§7 homogeneous-necklace bijection extends to these necklaces.
[arXiv v4, §8, p. 24](https://arxiv.org/pdf/2405.08937v4#page=24) · [Journal, §8, p. 21 after Theorem 24](https://cs.uwaterloo.ca/journals/JIS/VOL29/Grinberg/grinberg2.pdf#page=21)

## Motivation

Theorem 7.1 of arXiv v4 and Theorem 19 of the journal use adjacent increments
for the identity product. The related `IdentityProductBracelets.card_orbits`
uses the same ordered identity-product words for the separate dihedral count.

## Gap

The ordinary cyclic seam forces the product of the increments to be one.
The general model needs an endpoint that encodes a product in K and respects
rotation and common left translation.

## Route

Write a vertex word as `(b₀, …, bₙ₋₁; h)` with `h ∈ K` and adjoin the
endpoint `bₙ = h b₀`. Common left multiplication by g sends h to
`g h g⁻¹`. A twisted left shift sends the word to
`(b₁, …, bₙ₋₁, h b₀; h)`. The increments `bᵢ⁻¹ bᵢ₊₁` multiply in order
to `b₀⁻¹ h b₀`, survive translation unchanged and rotate once under the shift.
The inverse uses the ordered prefix products starting at one, with the full
product as twist. The two maps are inverse on the quotients since
reconstructing a vertex word normalizes it by translation by `b₀⁻¹`.

## Falsifier

A vertex word whose increment class changes under left translation or whose
increment list fails to rotate at the seam would invalidate the map. Two
inequivalent vertex classes with the same increment class, or a word whose
prefix reconstruction fails to map back to its class, would invalidate
the equivalence.

## Evidence

`TwistedNecklaces.result` proves that for every group, conjugation-closed K
and positive length there is exactly one equivalence from twisted vertex
classes to cyclic K-product necklaces that sends each representative to
the cyclic class of its ordered increment word. The witness is
`necklaceEquiv`. Ordered prefixes give its inverse and quotient induction
gives uniqueness from the representative rule.
[Lean source](../D5/S3/Combinatorics/GroupWords/TwistedNecklaces.lean) · [Frozen state](../Golden/Frozen/state/D5/S3/Combinatorics/GroupWords/TwistedNecklaces.lean.json) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44829)

## Triage

The construction applies to arbitrary groups and all positive lengths.
At length one both quotient types are indexed by K.
[Library note](../Library/ArithUnits/grinbergmao2024identityproduct.md) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44829)

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature search remains unverified.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44829)
