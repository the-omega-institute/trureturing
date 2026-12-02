---
slug: kmv-q38-representation-automorphism
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.result
---

# Kaygorodov–Martín González–Viruel Question 38 on automorphisms and representations

## Problem

The second sentence of Question 38, in §2.2.5 of *Evolution algebras: a survey of results and a list of open problems*, asks the following. [Question 38](https://arxiv.org/html/2610.22248v1#Thmquestion38)

> Is $\operatorname{Aut}(A)=1$ equivalent to the non-existence of faithful associative commutative representations?

The assertion quantifies over fields and finite-dimensional perfect evolution algebras. The Lean claim takes fields, source spaces and representation targets in \(\mathrm{Type}\,0\). Triviality means every multiplicative linear automorphism is the identity. Nonexistence excludes every coefficient quadruple and every associative commutative scalar algebra with involution in the quantified universe, including nonunital, nonreduced and infinite-dimensional targets.

## Motivation

A multiplicative symmetry can coexist with an obstruction to injectivity inherited from a subalgebra.

## Gap

The two-dimensional obstruction is due to Cabrera Casado et al., Theorem 3.10 for \(A_{3,\alpha}\). The counterexample combines its \(\alpha=1\) instance in characteristic two with a nontrivial automorphism of a three-dimensional perfect algebra. [Reference note](../Library/QuadraticForms/cabreracasado2024hopf.md) · [Theorem 3.10](https://arxiv.org/html/2407.15769v2#S3.Thmlemma10) · [Preregistration #35537](https://github.com/the-omega-institute/trureturing/issues/35537)

## Route

Over \(\mathbb F_2\) take a natural basis \(e_0,e_1,f\) with \(e_0^2=e_0\), \(e_1^2=e_1\), \(f^2=e_0+e_1+f\) and zero mixed products. Its basis squares span the algebra. Transposing \(e_0,e_1\) and fixing \(f\) preserves the multiplication and gives a nonidentity linear automorphism.

The subalgebra spanned by \(x=e_0+e_1\) and \(y=f\) has \(x^2=x\), \(y^2=x+y\) and \(xy=yx=0\). Every representation would restrict to this subalgebra. Lean proves the \(A_{3,1}\) obstruction over \(\mathbb F_2\) using the shared four-coefficient product and both mixed equations. They force the image of \(x\) to vanish for every coefficient quadruple in any target universe. Since \(x\ne0\), a faithful representation is impossible.

## Falsifier

For this witness, an injective representation would map \(x\) to a nonzero element satisfying the obstructed equations. The automorphism check also requires that the transposition preserve the square of \(f\).

## Evidence

The frozen theorem `D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.result` is the literal negation of `claim`. It specializes the universe-polymorphic target obstruction to the universe of the claim. The Blueprint binds the theorem to this sentence.

## Triage

The implication from nonexistence of faithful representations to trivial automorphism group fails, refuting the equivalence.

## ASSUMED-UNVERIFIED

Exhaustive literature coverage and publication priority remain unverified.
