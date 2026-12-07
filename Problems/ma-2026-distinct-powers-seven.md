---
slug: ma-2026-distinct-powers-seven
bibkey: ma2026distinctpowers
doi: 10.48550/arXiv.2611.13582
url: https://arxiv.org/abs/2611.13582v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour.result
---

# Ma's seven-element distinct-powers question

## Problem

Dingying Ma asks about the unrestricted case $n=7$ of the distinct-powers question in *On Distinct Powers in Finite Groups*, arXiv:2611.13582v1, §9, p. 16. For every finite group $G$ with no elements of orders $2,\ldots,8$, and every seven-element subset $A$ of $G$, does an enumeration $a_1,\ldots,a_7$ of $A$ exist for which $a_1,a_2^2,\ldots,a_7^7$ are pairwise distinct? [First arXiv version](https://arxiv.org/abs/2611.13582v1) · [Issue #38571](https://github.com/the-omega-institute/trureturing/issues/38571)

## Motivation

The class of an element of $A$ consists of the elements of $A$ that generate the same cyclic subgroup. The size-four theorem handles every partition of $A$ into classes of size at most four. The seven-element question also includes classes of size five, six, and seven.

## Gap

A large class requires a simultaneous assignment of distinct exponents to distinct generators of one cyclic subgroup. Distinct unit coordinates modulo the full subgroup order can become equal after reduction to a prime factor.

## Route

Use full-order unit coordinates, with a Vandermonde argument below order 49 and collision counting at orders at least 49. The small-order six-coordinate block uses exponents $1,3,4,5,6,7$. The large-order six-coordinate block uses $2,3,4,5,6,7$. The five-coordinate block uses $3,4,5,6,7$, and the seven-coordinate block uses every exponent. Cross-class powers are separated by preservation of their generated subgroups.

## Falsifier

A finite group with the stated order exclusions and a seven-element subset for which every one of its enumerations has a power collision would refute the assertion.

## Evidence

The Lean assertion is `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven.result`. Its equivalence from `Fin 7` to the subtype of members of $A$ enumerates each element once. Applying the exponent `i + 1` to the element at zero-based index `i` produces an injective map to $G$.

## Triage

The target is the full seven-element question for arbitrary finite groups with the stated exclusions. The hypothesis on group element orders permits the identity in $A$. The unrestricted question for arbitrary subset size remains outside the scope of this theorem.

## ASSUMED-UNVERIFIED

Completeness of the literature screen and publication priority are unverified. The source locator follows the repository's versioned source note. [Source note](../Library/FiniteGroups/ma2026distinctpowers.md)
