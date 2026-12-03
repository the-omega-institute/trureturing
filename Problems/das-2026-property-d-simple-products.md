---
slug: das-2026-property-d-simple-products
bibkey: das2026propertyd
doi: 10.48550/arXiv.2611.36043
url: https://arxiv.org/abs/2611.36043v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.propertyD_pi_iff_subset_order_injective
---

# Das Problem 7.3 for direct products of nonabelian simple groups

## Problem

Angsuman Das, *Finite groups with no two normal subgroups of the same order*,
arXiv:2611.36043v1, Problem 7.3, printed page 9, asks the following question.

> Describe the non-solvable groups with property D. In particular, determine when a
> direct product of non-abelian simple groups, and when a perfect group, has property D.

Issue #38408 preregisters the direct-product clause. The perfect-group and
general nonsolvable-group questions are outside this settlement.
[Problem 7.3](https://arxiv.org/html/2611.36043v1#S7.Thmtheorem3) ·
[Issue #38408](https://github.com/the-omega-institute/trureturing/issues/38408)

## Motivation

Das's Corollary 5.3 covers finite products of two groups of coprime orders.

## Gap

Let $I$ be a finite index set and let $S_i$ be a finite nonabelian simple group
for each $i\in I$. The group $\prod_{i\in I} S_i$ has property D exactly when
the map $J\mapsto \prod_{j\in J}|S_j|$ is injective on subsets $J\subseteq I$.
Lean quantifies over `[Finite ι]`, `[∀ i, Group (S i)]`, `[∀ i, Finite (S i)]`,
`[∀ i, IsSimpleGroup (S i)]` and `∀ i, ¬ IsMulCommutative (S i)`.
`Finset ι` represents all subsets of the finite index type. The criterion
directly uses the existing `PropertyD` from `CoprimeProduct.lean`.

## Route

For $N \triangleleft \prod_i S_i$, take the active indices to be those at which some
$x\in N$ has $x_i\ne 1$. The center of $S_i$ is trivial by simplicity and
noncommutativity. Choose $y\in S_i$ that does not commute with $x_i$. Its
single-coordinate inclusion has a commutator with $x$ in $N$ which is
nonidentity precisely at $i$. The pullback of $N$ to $S_i$ is thus normal and
nontrivial, hence all of $S_i$. The active coordinates give the whole
subproduct by multiplying the single-coordinate tuples. Conversely,
coordinate subproducts are normal. A nonidentity element in each factor
tests its index for membership in the subset, proving uniqueness.

Restricting to the active coordinates and extending back by the identity
give inverse maps, so the order of $N$ is $\prod_{j\in J}|S_j|$. Equal
subgroup orders are exactly collisions of the subset products. For the empty
family there is just the empty subset with product one. Equal-order factors
at distinct indices, including repeated isomorphic factors, give distinct
singleton subsets with the same product.

## Falsifier

A normal subgroup outside the coordinate subproducts would refute the
classification. A collision between distinct subsets in a product with
property D, or failure of property D when the subset-order map is injective,
would refute the criterion.

## Evidence

Das's Definition 1.1 gives the predicate. The preregistration records the bounded
literature search.
[Source note](../Library/FiniteGroups/das2026propertyd.md)

## Triage

Theorem for the direct-product clause of Problem 7.3.

## ASSUMED-UNVERIFIED

External priority remains unverified.
