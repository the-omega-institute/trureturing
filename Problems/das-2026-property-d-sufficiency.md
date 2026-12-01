---
slug: das-2026-property-d-sufficiency
bibkey: das2026propertyd
doi: 10.48550/arXiv.2611.36043
url: https://arxiv.org/abs/2611.36043v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.das_problem_7_1_sufficiency
---

# Das Problem 7.1 sufficiency

## Problem

Angsuman Das, *Finite groups with no two normal subgroups of the same order*,
arXiv:2611.36043v1, printed page 9, Problem 7.1.

> Determine the positive integers n for which there exists a non-cyclic group
> of order n with property D. By Lemma 2.1(4), a necessary condition is that there exists a
> non-nilpotent group of order n. Is this condition sufficient?

The sufficiency question was preregistered in [#36668](https://github.com/the-omega-institute/trureturing/issues/36668).
The Lean theorem quantifies over all positive natural numbers. Its antecedent
and conclusion each quantify over actual finite group carriers. Property D
requires equality of any two normal subgroups with equal cardinality.

## Motivation

Das proves necessity in Lemma 2.1(4). Sufficiency identifies the orders that
support a noncyclic group with property D by the nilpotent-number criterion.

## Gap

The two-prime arithmetic witness alone gives the elementary abelian
semidirect product in the proof of the nilpotent-number characterization.
For larger prime powers the property D construction requires a compatible
lift of the irreducible action and an order calculation for every normal
subgroup.

## Route

`pakianathan_shankar_bridge` derives the congruence from a nonnilpotent group
of order n. In the least-order counterexample the proper subgroups and
smaller quotients are nilpotent. The normalizer condition and the conjugacy
orbits of maximal subgroups give a proper nontrivial normal subgroup.
Preimages and characteristic Sylow subgroups give the two-prime
decomposition, and a nonnormal Sylow subgroup gives the congruence.

Writing f for the least positive congruence exponent and the p-valuation as
kf+r, the construction lifts an order-q irreducible residue action to
(ZMod (p^k))^f. The q^b factor acts through its quotient of order q. A normal
subgroup has one invariant layer and one subgroup from each cyclic factor.
Its order recovers the three coordinates through prime valuations and
Euclidean division. The final coprime cyclic factor gives the requested order.

## Falsifier

A positive order admitting a nonnilpotent finite group, at which every
noncyclic finite group has distinct normal subgroups of equal order, would
negate the exact statement.

## Evidence

- [Das, Definition 1.1, Corollary 5.3 and Problem 7.1](../Library/FiniteGroups/das2026propertyd.md)
- [Pakianathan and Shankar, Theorem 1](../Library/FiniteGroups/pakianathanshankar2000nilpotent.md)

## Triage

The Lean result proves sufficiency for the full range of orders. The
construction includes reduction at k=1, the trivial central factor at r=0,
the faithful order-q action at b=1, and p=2. The nontrivial coprime part can
contain arbitrary powers of other primes.
