---
slug: nhan-2026-small-field-triangular-reversibility
bibkey: nhan2026infinitelowertriangular
doi: 10.48550/arxiv.2611.31887
url: https://arxiv.org/abs/2611.31887v1
triage: theorem
motivation_gids:
  - D5/S3/ArithUnits/SmallFieldTriangularReversibility.result
---

# Nhan’s two small-field triangular reversibility cases

## Problem

The paragraph immediately after Theorem A in Pham The Nhan’s arXiv:2611.31887v1, printed p. 2, says that the theorem “applies over every field with at least four elements, including all algebraically closed fields, but leaves the cases F₂ and F₃ open.” [Versioned PDF](https://arxiv.org/pdf/2611.31887v1#page=2) · [Library note](../Library/Algebra/nhan2026infinitelowertriangular.md) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/35969)

## Motivation

An automorphism of the direct sum of countably many copies of a field has a column-finite matrix and a column-finite inverse. The problem asks for a lower unitriangular automorphism conjugate to its inverse by a lower triangular automorphism, with no two-involution factorization in the full group.

## Gap

Theorem A treats fields of cardinality at least four. The two smaller fields require different parameters. The frozen theorem uses period six and the subsequent optimal-period proof obtains period four.

## Route

On the Laurent space let x = t² and use the two-by-two Laurent operator over F[x,x⁻¹]. A base-field-linear reverser commutes with the quartic scalar given by the sum of the operator and its inverse after subtracting 2. The inverse shift on the module of bilateral quartic recurrences has a monic annihilator. Reversing it yields a forward annihilator with constant term one. The irreducible cubic factor of the quartic relation has nonunit constant term. A Bézout identity after clearing denominators therefore forces the remaining linear relation, which gives Laurent-linearity. The determinant obstruction follows by degree descent in the centralizer norm form.

Use the ordered blocks hᵏ(1,t,t²,f,tf,t²f), where f = ut + (u−1), w = u²x − (u−1)², and h = w/x. Take u = x over F₂ and u = x−1 over F₃. Multiplication by t⁷ and t¹³, respectively, gives the two conjugators.

## Falsifier

A failure of lower triangularity, the unit diagonal of A, the simultaneous six-index shift, or the inverse conjugacy invalidates the proposed pair in its field. Two square-one automorphisms in the full column-finite group whose product is the proposed A also invalidate that witness. A refutation of the existence claim would rule out every pair satisfying all the clauses in at least one of the two fields.

## Evidence

The Lean conclusion asserts the two cases on finitely supported coordinate sequences, including both lower triangular conditions, unit diagonal, six-periodicity, conjugacy, and the exclusion of products of any two involutions in the full group. [Lean module](../D5/S3/ArithUnits/SmallFieldTriangularReversibility.lean) · [Blueprint](../Blueprint/D5/S3/ArithUnits/SmallFieldTriangularReversibility.md)

## Triage

### What the settlement shows

- **Proved.** The two small-field existence cases admit period six. The full-group obstruction uses the quartic commutation relation together with the odd determinant exponent of multiplication by t. See `D5/S3/ArithUnits/SmallFieldTriangularReversibility.result`.
- **Proved in the subsequent written argument.** Both small fields admit period four, and every reversible pair of common period one, two or three over any field admits a two-involution factorization. The optimal common period is four. [Proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1189)

## ASSUMED-UNVERIFIED

Historical priority outside the sources recorded in the preregistration remains unverified.
