---
slug: elizalde-deutsch-2021-unimodal-asymmetry
bibkey: elizaldedeutsch2021asymmetry
doi: null
url: https://arxiv.org/abs/2107.06188v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula.card_unimodalFiber_formula
---

# Elizalde–Deutsch Problem 7.1

## Problem

> Find the generating function U(t,z) for unimodal compositions where t marks the degree of asymmetry and z marks the sum of the parts.

The compositions are nonempty lists of positive integers that weakly increase to a peak and weakly decrease thereafter. The statistic counts unequal pairs of parts reflected about the center. [Problem 7.1](https://arxiv.org/html/2107.06188v1#S7) · [Issue #46429](https://github.com/the-omega-institute/trureturing/issues/46429)

## Motivation

The specializations at t equal to zero and one enumerate symmetric and arbitrary unimodal compositions, respectively. The full bivariate function distinguishes every possible number of unequal mirrored pairs. [Section 7](https://arxiv.org/html/2107.06188v1#S7)

## Gap

The source gives the two specializations. The question asks for the coefficients for every size and degree.

## Route

Peel both endpoints whenever each is at most its inward neighbor and the middle is nonempty. The removed pairs form a coordinatewise nondecreasing chain bounded by the terminal endpoints. The terminal list is a singleton, an equal pair, or a monotone list with distinct endpoints. Reversing the list exchanges the two strict orientations and preserves both statistics.

## Falsifier

A positive unimodal composition with no corresponding admissible reconstruction, or with more than one, would invalidate the coefficient formula. A discrepancy between the finite counts and either bounded recurrence would invalidate the corresponding factor.

## Evidence

$P_{a,b}$ counts bounded pair chains and $M_{a,b}$ counts bounded increasing middle lists. Their coefficients are determined by the guarded recurrences in the [coefficient blueprint](../Blueprint/D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients.md). The [formula blueprint](../Blueprint/D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula.md) gives the identity at every size and degree.

## Triage

Tier 1. The two recurrences and the coefficient formula apply to all sizes and degrees.

## ASSUMED-UNVERIFIED

Global publication priority remains unverified.
