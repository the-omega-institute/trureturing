---
slug: duric-jevdenic-stopar-question-24
bibkey: duricjevdenicstopar2018compression
doi: 10.48550/arXiv.1810.02776
url: https://arxiv.org/pdf/1810.02776v1#page=5
triage: theorem
---

# Natural compression of zero-product digraphs

## Problem

Đurić, Jevđenić and Stopar ask in Question 2.4, printed p. 5,
“Does the conclusion of Proposition 2.3 hold for any finite unital ring A?”
[Versioned question](https://arxiv.org/pdf/1810.02776v1#page=5) ·
[Reading note](../Library/Semigroups/duricjevdenicstopar2018compression.md)

## Motivation

Proposition 2.3 gives the conclusion for finite products of finite
unital algebras over fields. The question permits arbitrary finite
unital rings and keeps naturality under every unital homomorphism.
The graph relation tests the ordered product for every pair of
representatives, including pairs in the same class.

## Gap

If a and b are in the same class in A, there must be units u and v
of A such that a = bu and a = vb. The family of equivalences must
have exact zero-product adjacency and induce the stated functor on
all finite unital rings.

## Route

For a finite abelian group G and subgroup H, a point outside H has
nonzero image in a cyclic coordinate of G/H. A preimage of the
coordinate generator supplies an element of that order in G. Embed
the coordinate into G and compose to obtain an endomorphism that
vanishes on H and detects the point.

Apply naturality to left multiplication in the additive endomorphism
ring and right multiplication in its opposite. Zero-product
compatibility identifies the endomorphism vanishing tests and hence
the two pairs of generated ideals. Proposition 2.2 supplies the
ideal-to-unit implication and its opposite-ring counterpart. An
idempotent power of the multiplier gives an explicit unit when both
ideal equalities are available.

## Falsifier

A family inducing the prescribed quotient functor would falsify the
assertion if it identified two elements that failed either unit
equation in their finite unital ring.

## Evidence

The Lean theorem quantifies over a natural family on all finite unital
rings in an arbitrary universe. The two conversion definitions recover
both presentations of the hypotheses, including exact adjacency and
the functor laws. Both unit equations are checked in Lean.
[Lean result](../D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.lean) ·
[Preregistration #37011](https://github.com/the-omega-institute/trureturing/issues/37011)

## Triage

The theorem answers Question 2.4 affirmatively. The proof identifies
principal one-sided ideals by testing zero products after the two
regular representations. The zero ring is included.

In the commutative ring `F₂[x,y]/(x,y)²`, the classes of x and y
have the same annihilator `(x,y)` and distinct generated ideals.
For any commutative ring, equality of annihilators gives a setoid
compatible with zero products in both factors. This example shows
that zero-product compatibility in a single ring alone cannot give
the unit equations.

## ASSUMED-UNVERIFIED

The bounded search recorded in the preregistration found no earlier
solution for all finite noncommutative rings. Retention of the question
in the published journal version was not verified.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/37011)
