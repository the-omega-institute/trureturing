---
slug: duric-jevdenic-stopar-question-24
bibkey: duricjevdenicstopar2018compression
doi: 10.48550/arXiv.1810.02776
url: https://arxiv.org/pdf/1810.02776v1#page=5
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent
---

## Problem

Đurić, Jevđenić and Stopar ask in Question 2.4, “Does the conclusion of Proposition 2.3 hold for any finite unital ring A?” [Versioned question, printed p. 5](https://arxiv.org/pdf/1810.02776v1#page=5)

## Motivation

Proposition 2.3 proves unit association for finite products of finite unital algebras over fields. Its hypotheses specify a family of quotient digraphs on all finite unital rings, with exact adjacency for each ordered pair of representatives, including loops. Every unital ring homomorphism induces the map on quotient classes.

## Gap

If the prescribed functor identifies the classes of two elements $a,b$ in an arbitrary finite unital ring $A$, the conclusion requires two units $U,V$ of $A$ satisfying $a=bU$ and $a=Vb$.

## Route

For a finite abelian group $G$ and subgroup $H$, a cyclic coordinate of $G/H$ detects each point outside $H$. A suitable multiple of a preimage of the coordinate generator gives an element of the same order in $G$. Composing the coordinate with the resulting cyclic embedding gives an endomorphism of $G$ that vanishes on $H$ and detects the point.

Apply naturality to left multiplication in the additive endomorphism ring and right multiplication in its opposite. Zero-product compatibility gives the same endomorphism vanishing tests for the two right ideals and for the two left ideals. The separation argument gives equality in each pair. The proof constructs the unit using the idempotent power of a multiplier and its complement, implementing the implication of Proposition 2.2 and its opposite-ring form. [Propositions 2.2–2.3](https://arxiv.org/pdf/1810.02776v1#page=4)

## Falsifier

A family satisfying the exact adjacency and morphism rules would falsify the conclusion if it identified two elements in a finite unital ring for which either unit equation had no solution.

## Evidence

`QuotientDigraphFunctor.toCompression` obtains naturality and zero-product compatibility from the exact vertex-map and adjacency equations. Equal quotient classes then give the input to `exists_units_of_equivalent`, which proves both equations for any finite unital ring, including the zero ring. [Lean result](../D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.lean) · [Preregistration #37011](https://github.com/the-omega-institute/trureturing/issues/37011)

## Triage

**Proved.** The unrestricted conclusion of Proposition 2.3 follows from its original quotient-functor hypotheses. The separating endomorphisms identify the principal ideals before Proposition 2.2 applies. The proof covers noncommutative rings, the zero ring and loops under the same hypotheses.

**Single-ring obstruction.** In $\mathbb F_2[x,y]/(x,y)^2$, the classes of $x$ and $y$ have the same annihilator $(x,y)$ and distinct principal ideals. Multiplication by either class sends a ring element to its scalar part times that class. Equality of annihilators gives zero-product compatibility in both factors in this commutative ring. The distinct principal ideals rule out unit association, so compatibility within a single ring is insufficient.

## ASSUMED-UNVERIFIED

The bounded search in the preregistration found no earlier solution for all finite noncommutative rings. Retention of the question in the published journal version remains unverified. [Literature scope](https://github.com/the-omega-institute/trureturing/issues/37011)
