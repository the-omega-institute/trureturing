---
slug: khan-hayat-haidar-2026-splice-adjacency-table
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/abs/2612.29991v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable.Row
---

# All-k adjacency tables of splices

## Problem

Section 9 of Khan, Hayat and Haidar's arXiv:2612.29991v1 asks whether other operations admit an adjacency table for every multiplicity k, and explicitly includes the splice. The operation identifies chosen vertices of disjoint factors, as in the two-factor splice in §2.2 of Klavžar, Rahbarnia and Tavakoli's arXiv:2101.10012v2. The theorem handles a finite family of possibly different finite simple rooted factors, including disconnected and singleton factors. The rooted-product clause has its own settlement and its roots remain distinct. [Section 9](https://arxiv.org/html/2612.29991v1#S9.SSx1) · [Original splice reference](https://arxiv.org/abs/2101.10012v2) · [Issue #46383](https://github.com/the-omega-institute/trureturing/issues/46383) · [Rooted-product dossier](khan-hayat-haidar-2026-rooted-product-adjacency-table.md)

Definition 3.1 minimizes the size of a selected set S with at least k distinguishers of each distinct pair, at least a members outside each open neighborhood and at least b members inside each closed neighborhood. Adjacency distance is 0 at equality, 1 on edges and 2 otherwise. A selected target counts in both neighborhood tests. Here k is positive and a and b are natural numbers at most k. The empty feasible family has minimum infinity. [Definition 3.1](https://arxiv.org/html/2612.29991v1#S3.Thmtheorem1)

## Motivation

Root choice affects the result even with the same unrooted factors. Identifying endpoint roots of two copies of P₃ gives the path on five vertices. One landmark can produce at most three different distances, while the first and third path vertices give the five distinct vectors (0,2), (1,1), (2,0), (2,1) and (2,2). Identifying the middle roots gives the star with four leaves. Any two unselected leaves have identical distances to all selected vertices, so at least three leaves must be selected. Three leaves distinguish all five vertices. Thus the two adjacency dimensions at k=1 and a=b=0 are 2 and 3. The common root has degree 2 in the first splice and 4 in the second, by summing the degrees of the local roots.

## Gap

The ordinary factor tables discard root membership and the joint observations needed to count the contribution of a vertex that belongs to every factor. The splice needs to account for that vertex only once in both pair tests and the cost.

## Route

Reuse the frozen row type, row realization and row costs of the rooted-product table. The row retains one root bit and nine capped counts. A row assignment has a common bit e, and the global set consists of the disjoint selected nonroots and the root when e is true. Let the bit also denote 0 or 1 in arithmetic. The root-target local-external field with false hypothetical adjacency counts selected neighbors of the root plus the bit. The root's outside field counts selected nonneighbors plus the bit. Subtracting the bit after capping recovers these two nonroot counts capped at k minus the bit.

Pairs of nonroots in the same factor use the corresponding local minimum. A root and a nonroot use the mixed-pair local minimum plus selected root neighbors from other factors. For nonroots in two different factors, a nonroot landmark distinguishes the pair exactly when it lies in the respective local closed neighborhood. The common root counts once if selected and adjacent to exactly one target. For each fixed target pair, taking the smaller of the two sums of local-external counts with matching hypothetical bits gives precisely this corrected count. Testing both bits allows the minima over the targets in each factor to be taken separately for each bit.

For nonroot targets, the outside count adds the selected nonroots of all other factors, and the closed count is local. At the common root the outside and closed counts sum the respective nonneighbor and neighbor counts, with the bit added once. Capping preserves the required threshold comparisons. Empty pair and target classes have capped minimum k.

Take the least adjusted cost of compatible realized rows, subtracting the bit from each local cost and adding it once. Restriction gives an assignment of cost at most the global set size. A finite-cost assignment gives simultaneous local minimizers that realize every coordinate and assemble to a feasible set of the adjusted size. These two constructions give equivalence at every finite budget, which determines the extended-natural entry including infinity.

## Falsifier

A feasible set with incompatible restriction rows, a finite-cost compatible assignment whose local minimizers assemble to an infeasible set, or a mismatch in the optimum at any finite budget would refute the composition rule.

## Evidence

| Source clause | Lean counterpart in `SpliceAdjacencyTable` |
| --- | --- |
| Finite heterogeneous splice with a common root | `Vertex`, `splice` |
| Definition 3.1 on actual local selections | `feasible_iff_compatible` |
| Exact test on restrictions of a global selection | `feasible_iff_restricted_rows` |
| Composition at every finite budget B | `budget_iff` |
| Exact table entry in the extended naturals | `adjacencyEntry_eq_tableEntry` |

The empty index family yields the single common root. The same theorem and rows handle singleton and disconnected factors. At a=b=0 the entry gives the k-adjacency dimension. [Lean source](../D5/S3/Combinatorics/Graph/Distances/SpliceAdjacencyTable.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/SpliceAdjacencyTable.md)

## Triage

Tier 1, the splice clause of the published question. Klavžar, Rahbarnia and Tavakoli study lower bounds for ordinary k-metric dimension for the two-factor operation. The result here composes the adjacency table of Definition 3.1. [Original splice reference](https://arxiv.org/abs/2101.10012v2) · [Issue #46383](https://github.com/the-omega-institute/trureturing/issues/46383)

### What the settlement shows

The shared-root correction and adjusted row cost give exact composition for every finite budget and every extended-natural entry. The terminal declarations are `D5/S3/Combinatorics/Graph/Distances/SpliceAdjacencyTable.budget_iff` and `D5/S3/Combinatorics/Graph/Distances/SpliceAdjacencyTable.adjacencyEntry_eq_tableEntry`. The settlement answers the splice clause of §9. The other graph operations and running-time questions in §9 have their own scopes.

The source-bound registrations for the budget and entry theorems validate. The two feasibility equivalences have compiled Reg evidence and an unresolved source-binding check. [Issue #46383](https://github.com/the-omega-institute/trureturing/issues/46383)

## ASSUMED-UNVERIFIED

Publication priority beyond the scope of issue #46383 remains unverified. [Issue #46383](https://github.com/the-omega-institute/trureturing/issues/46383)
