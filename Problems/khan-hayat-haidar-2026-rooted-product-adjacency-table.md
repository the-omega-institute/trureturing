---
slug: khan-hayat-haidar-2026-rooted-product-adjacency-table
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/abs/2612.29991v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.Generator
---

# All-k adjacency tables of rooted products

## Problem

Khan, Hayat and Haidar ask in §9 whether other graph operations admit an adjacency table for every k, explicitly including rooted products. The scoped problem is the rooted-product clause for a finite simple base graph and a family of finite simple factors with a specified root in each factor. The usual product with identical rooted factors is included. Within each copy adjacency is that of its factor, and between distinct copies only the two roots can be adjacent, exactly across a base edge.

Definition 3.1 uses adjacency distance zero at equality, one on edges and two otherwise. The entry at natural thresholds a,b ≤ k is the minimum cardinality of a k-adjacency generator S satisfying both |S ∖ N(x)| ≥ a and |S ∩ N[x]| ≥ b at every vertex. Here N(x) is the open neighborhood and N[x] the closed neighborhood. A selected target itself contributes to both neighborhood counts. Section 1 discusses the self-witness convention in the cited locating-set definition, and §3 identifies the intended strictly locating numbers with the k=2, b=0 entries. The formalization uses the literal Definition 3.1. The minimum is extended by infinity for infeasibility. [Definition 3.1](https://arxiv.org/html/2612.29991v1#S3.Thmtheorem1) · [Section 9](https://arxiv.org/html/2612.29991v1#S9.SSx1) · [Preregistered scope, issue #46347](https://github.com/the-omega-institute/trureturing/issues/46347)

## Motivation

The root's location matters. With base K₂ and two copies of P₃, taking endpoint roots gives P₆ and adjacency dimension two at k=1. Taking middle roots gives two adjacent centers with two leaves each and adjacency dimension three. The ordinary unrooted tables of both factors are identical in the two cases. Root status is needed to resolve the contribution from other copies.

## Gap

The ordinary factor table retains only minimum sizes for generator and neighborhood tests across all vertices. A rooted product needs the simultaneous local observations determining how selected roots and nonroots in other copies affect each of those tests.

## Route

For a selected local set retain one root-membership bit and nine counts capped at k. Retain the number of selected nonroots, two minima of distinguishers of distinct local pairs indexed by mixed root status, four minima of distinguishers of a local target versus a hypothetical external target indexed by local root status and external adjacency to the local root, and two minima of numbers outside the open neighborhood indexed by target root status. Empty classes have capped minimum k. Thus there are at most 2(k+1)^9 row codes per factor. Give each row the least cardinality of a single set realizing the complete row, or infinity when unrealized.

For pairs within one copy, selected roots of neighboring copies add distinguishers precisely for mixed pairs. For targets in different copies, their two copies give the local-external contributions and selected roots in other copies contribute when their adjacencies to the two targets differ. For each outside-open-neighborhood constraint, other copies contribute selected nonroots and nonadjacent selected roots. For each closed-neighborhood constraint, they contribute adjacent selected roots, and the local contribution is the local-external count for false external adjacency. All comparisons are preserved at thresholds at most k after capping.

The product set partitions into local sets. Their signatures satisfy the tests exactly when the product set is feasible, and their summed row costs are no greater than its size. Conversely a compatible assignment with finite summed cost admits local minimizers attaining all fields simultaneously. Their disjoint union has that size and satisfies every constraint.

## Falsifier

A missed pair or domination condition, a compatible finite-cost assignment whose minimizers fail a product constraint, or a feasible set whose local rows are incompatible would defeat the budget equivalence. A difference between the table minimum and the global minimum at any finite budget would defeat the entry equality.

## Evidence

| Source clause | Lean counterpart |
| --- | --- |
| Heterogeneous finite rooted factors and base graph | `rootedProduct G H r` on `Σ i, V i` with finite base and finite fibers |
| Definition 3.1 | `Feasible` uses the frozen `Generator` and `outside` with the closed-neighborhood filter |
| Complete local rows | `Row k`, `signature`, `rowCost`, `factorRows` |
| Base graph tests | `Compatible` |
| Every finite budget | `budget_iff` |
| All entries including infinity | `adjacencyEntry_eq_tableEntry` |

The two terminal declarations quantify over all natural k, a and b with a ≤ k and b ≤ k, and the budget theorem also quantifies over all natural B. The finite optimizer enumerates realized rows and minimizes the sum of costs in the extended naturals. Both statements allow singleton and disconnected factors. The formal domain also admits k=0 and an empty base. [Lean source](../D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable.md)

## Triage

Tier 1, the rooted-product clause of the published question in §9. [Issue #46347](https://github.com/the-omega-institute/trureturing/issues/46347)

### What the settlement shows

The budget equivalence and extended-natural entry equality give a uniform exact composition rule for every k, including the ordinary adjacency dimension at a=b=0. The decisive information is root-aware simultaneous minima and the additive partition of distinguisher and neighborhood counts across copies. The two theorems are `D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable.budget_iff` and `D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable.adjacencyEntry_eq_tableEntry`. Other operations listed in §9 and running-time bounds for this optimizer remain outside the settled clause.

The source-bound Reg binding for `adjacencyEntry_eq_tableEntry` is validated. The compiled registration of `budget_iff` has an unresolved source-dependency verdict, tracked in issue #46347 under §3.9.

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature and repository screen in issue #46347 remains unverified. [Literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md) · [Issue #46347](https://github.com/the-omega-institute/trureturing/issues/46347)
