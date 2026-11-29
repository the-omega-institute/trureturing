---
slug: kmv-q38-tight-p-algebra-hopf
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.result
---

# Kaygorodov–Martín González–Viruel Question 38 on tight p-algebras

## Problem

The first sentence of Question 38, in §2.2.5 of *Evolution algebras: a survey of results and a list of open problems*, asks the following. [Question 38](https://arxiv.org/html/2610.22248v1#Thmquestion38)

> For perfect evolution algebras of arbitrary dimension, is a faithful tight $p$-algebra isomorphic to the Hopf algebra representing $\mathbf{Aut}(A)$?

The affirmative existence interpretation quantifies over fields and finite-dimensional evolution algebras with a natural basis and products spanning the algebra. If the algebra admits a faithful associative commutative representation for some ordered coefficient quadruple, it asks for a quadruple whose tight universal algebra has an injective representing map and is isomorphic, as a scalar algebra, to a Hopf algebra representing the full automorphism functor. Lean quantifies over fields, source spaces and the tight, Hopf and coefficient algebras in \(\mathrm{Type}\,0\). The functor compares all automorphisms after extension of scalars, with composition and naturality. The comparison map is linear, multiplicative and bijective, so it transports the Hopf algebra's unit.

## Motivation

A faithful ordinary representation need not give a tight universal algebra with enough field-valued characters to represent the automorphisms. The character bound applies uniformly to all four coefficients.

## Gap

The survey records the dimension-two results. Cabrera Casado et al. give the tight universal property and four-coefficient law used here. Their Proposition 4.5 assumes the identification and derives consequences under that assumption. [Reference note](../Library/QuadraticForms/cabreracasado2024hopf.md) · [Preregistration #35535](https://github.com/the-omega-institute/trureturing/issues/35535)

## Route

Take \(A=\mathbb F_2^5\) with coordinate multiplication. Its natural basis consists of five pairwise orthogonal idempotents, whose squares span \(A\). The identity representation with identity involution and \(p(a,b)=ab\) is faithful. Each coordinate permutation gives a distinct automorphism over \(\mathbb F_2\), hence a distinct \(\mathbb F_2\)-point of any representing Hopf algebra.

For any coefficient quadruple, pair a character of the tight algebra with its composite with the involution. The paired map is equivariant into \(\mathbb F_2^2\) with the swap involution. Its values on the five basis images determine the character by tight universality. The resulting tuple has idempotent entries and both ordered mixed products vanish. Multiplying a linear relation by a nonzero entry isolates its coefficient, so the nonzero entries are linearly independent in a two-dimensional space. At most \(1+5\cdot3+\binom52 3^2=106\) tuples have support of size at most two. A scalar-algebra isomorphism would pull back \(5!=120\) distinct points to distinct characters, contradicting this bound.

## Falsifier

For this witness, a tight algebra for any coefficient quadruple with an isomorphism to a representing automorphism Hopf algebra would give an injection from the 120 permutations into the 106 tuples.

## Evidence

The frozen theorem `D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.result` is the literal negation of `claim`. Its proof uses the automorphism functor at the base field, tight universality and the kernel-checked tuple count. The Blueprint binds the theorem to this sentence.

## Triage

The affirmative existence interpretation is refuted. The obstruction to an isomorphism for this witness applies to every coefficient quadruple, including those whose tight representing map fails to be injective.

## ASSUMED-UNVERIFIED

Exhaustive literature coverage and publication priority remain unverified.
