---
slug: zderzhikov-shabanov-seven-coupons-three-draws
bibkey: zderzhikovshabanov2026groupdrawings
doi: 10.48550/arXiv.2611.38970
url: https://arxiv.org/abs/2611.38970v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Walks/CollisionPrefix
---

# Seven coupons in three triple draws

## Problem

Section 8 treats seven coupons with parameters `(a,b) = (7,3)` and `(7,4)`. For the latter, it asks which distributions maximize the probability of collecting all coupons within `k` draws for `k ≥ 3`. This dossier concerns `(a,b,k) = (7,4,3)`. [Versioned source, §8](https://arxiv.org/html/2611.38970v1#S8)

For a common law on the 35 triples, let three draws be independent. Determine the maximum probability that their union contains all seven coupons, and characterize every maximizing law. The maximum is one third. Equality holds exactly when one triple has mass one third, each of the four triples in its complement has mass one sixth, and every other triple has mass zero.

## Motivation

Complete coverage is an event on ordered draws from a finite space. The frozen collision-prefix module treats a related complete-coverage constraint on ordered walks. Here each triple draw carries a variable probability, and the question asks for the extremum over the whole probability simplex.

## Gap

Theorem 5.5 of the source restricts optimal disconnected supports. The three-draw question also allows connected supports and zero-weight triples. The preregistration records the source and the scope of the literature search. [Issue #39238](https://github.com/the-omega-institute/trureturing/issues/39238)

## Route

The coverage probability is a cubic sum over ordered covering triples of draws. A transfer removes one member of a supported pair with no supported covering completion while keeping the cubic constant. The pair-complete case reduces to nine covering types. Cone subdivisions give strict positivity of one minus three times the probability for eight types, and the remaining type has a sum-of-squares identity. A directional bound at its maximizing law rules out a final transfer into equality.

## Falsifier

A law with exact probability above one third would falsify the bound. An attaining law outside the stated family, or a law in the family with a different probability, would falsify the classification.

## Evidence

The exact Lean declarations are `seven_coupon_three_draw_maximum` and `seven_coupon_probability_eq_third_iff_starLaw` in `D5/S3/Combinatorics/Probability/SevenCoupons/Question8`. Their domain is the real simplex on all triples, and the objective counts all ordered covers.

## Triage

The three-draw bound and equality classification follow from the two endpoint theorems. There are exactly 35 maximizing laws because the coordinate of mass one third uniquely identifies the distinguished triple. The other draw counts and the expected-time and simultaneous-comparison questions in §8 remain outside this result.

## ASSUMED-UNVERIFIED

The literature finding is limited to the scope recorded in the preregistration.
