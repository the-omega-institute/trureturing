---
slug: genkin-2026-larger-box-six
bibkey: genkin2026unique
doi: 10.48550/arXiv.2612.19109
url: https://arxiv.org/abs/2612.19109v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction
---

# Genkin’s larger-box question in dimension six

## Problem

After Theorem 15, Genkin writes “We do not know whether larger boxes allow larger sets”. In dimension six the threshold is the reported 42-point packing containing zero in [−2, 2]⁶. The question asks for an admissible packing of more than 42 points in a larger box. [Section 6, p. 6](https://arxiv.org/pdf/2612.19109v1#page=6)

## Motivation

The paper uses injectivity on admissible sets to obtain order lower bounds for finite odd-order groups carrying unique multiset sums families. The frozen Banakh–Ravsky construction supplies a related example of using an explicit family and exact cardinality to obtain a lower bound in a finite additive setting. [Lemma 13](https://arxiv.org/pdf/2612.19109v1#page=5)

## Gap

The paper’s dimension-six optimality report assumes the box [−2, 2]⁶. The formal target is a finite set P of exactly 43 integer vectors in [−5, 5]⁶ containing zero, each with zero sum. For every ordered pair x, y in P there are a natural exponent j and a zero-sum integer vector z such that x − y = 2ʲz and either all coordinates of z are at least −1 or all are at most 1.

## Route

For d ≥ 3, prepend the negative coordinate sum to each tail. Use the zero tail, all sign tails, and both signs of the exceptional tails 4eᵢ − 1, where 1 is the all-ones vector. The tail distinguishes all labels. Divide each difference by its indicated power of two and check one of the two coordinate inequalities, including the prepended coordinate. The positive and negative exceptional labels are separate cases. [Preregistration #45211](https://github.com/the-omega-institute/trureturing/issues/45211)

## Falsifier

A collision of two labels, a coordinate outside the asserted box, or a difference that fails the dyadic membership condition would invalidate the witness. This includes differences between opposite exceptional signs at the same index and differences between an exceptional point and a constant sign vector.

## Evidence

`D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.packing_spec` gives the explicit set with 1 + 2ᵈ + 2d points in dimension d + 1, with each coordinate in [−d, d]. `D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.larger_box_six` instantiates d = 5 and gives the exact finite witness. Both declarations use the pinned Mathlib backend.

## Triage

### What the settlement shows

The six-dimensional question has an affirmative answer because 1 + 2⁵ + 2 · 5 = 43 > 42. The gain comes from adding both signs of each of the five exceptional tails to the origin and 32 sign tails. The same construction works uniformly from dimension four onward. The existence statement gives a lower bound on packings in dimension six. The resolution claim is scoped to this clause. The dimension-five question, exact packing maxima, and the independent asymptotic upper-bound question are outside its scope.

## ASSUMED-UNVERIFIED

The source review used the pinned paper and local repository searches. Publication priority and the paper’s reported search optimality have not been independently verified. The six-dimensional witness uses only the reported 42-point threshold.

The §3.9 Reg assessment covers both public theorems. The uniform theorem needs a source realization preserving the dimension telescope and the full conjunction. The six-dimensional theorem needs a source-bound realization of the full existential packing predicate. Compiled bindings remain outstanding for both. [Task #45211](https://github.com/the-omega-institute/trureturing/issues/45211)
