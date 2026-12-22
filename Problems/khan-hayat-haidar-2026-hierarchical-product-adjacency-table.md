---
slug: khan-hayat-haidar-2026-hierarchical-product-adjacency-table
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/abs/2612.29991v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.Generator
  - D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable.adjacencyEntry_eq_tableEntry
---

# All-k adjacency tables of marked hierarchical products

## Problem

Section 9 asks whether other operations, including hierarchical products, admit a Definition 3.1 adjacency table for every multiplicity k. The generalized hierarchical product in reference 30 takes two finite simple graphs G and H and any marked subset U of V(G). It has vertex set V(G) × V(H), uses the G-edges in each layer indexed by V(H), and joins copies of the same marked vertex across each H-edge. This includes the empty marking (disjoint G-layers), a singleton marking (the rooted product), every proper multi-vertex marking, and the full marking (the Cartesian product). [Section 9](https://arxiv.org/html/2612.29991v1#S9.SSx1) · [Reference 30, §2.1](https://arxiv.org/html/2101.10012v2#S2.SS1.p1.1) · [Issue #46395](https://github.com/the-omega-institute/trureturing/issues/46395)

The distance in Definition 3.1 is zero at equality, one on edges and two otherwise. A feasible set S has at least k distinguishers for every distinct pair, at least a selected vertices outside each open neighborhood, and at least b inside each closed neighborhood. A selected vertex itself contributes to both neighborhood constraints. The entry is the least size of a feasible set in the extended naturals, with infinity for infeasibility. [Definition 3.1](https://arxiv.org/html/2612.29991v1#S3.Thmtheorem1)

## Motivation

In the prior two-marked-vertex probe, take P₃ on vertices 0–1–2 over K₂. At (k,a,b) = (1,0,0), marking {0,2} gives 2, and marking {0,1} gives 3. The unmarked factors agree. At (7,0,0), a pair in this six-vertex graph has at most six distinguishers, so the entry is infinity. [Recorded question and probe scope](https://github.com/the-omega-institute/trureturing/issues/46395)

## Gap

An ordinary factor table records minimum cardinalities. Composition across multiple marked vertices requires counts by marked class and local minima indexed by the external distance rule. Reference 30 supplies the product definition and studies shortest-path metric dimension. The ordinary link is the heterogeneous rooted product over K₂, with the two link endpoints as roots, so the existing rooted-product theorem already supplies that adjacency table. [Reference 30](https://arxiv.org/html/2101.10012v2) · [Rooted-product result #46371](https://github.com/the-omega-institute/trureturing/pull/46371)

## Route

Give each marked vertex its own class and collect unmarked vertices in the remaining class. With c = |U| + 1, a row consists of c selected class counts, c² within-layer pair minima, c² minima for a local target against a hypothetical external rule, and c outside-open-neighborhood minima. Every coordinate is in Fin(k+1), with value k for empty minima. A rule gives distance one at its indicated marked class and two elsewhere, or distance two throughout. The constant-two rule counts the local closed neighborhood. Row cost minimizes over sets realizing all 2c²+2c coordinates together.

Test the four constraints using within-layer minima, the two local-external minima for a cross-layer pair, and the relevant outside or closed-neighborhood minima. Add the selected class counts from the remaining layers for which the corresponding external test holds. All threshold comparisons survive capping because a and b are at most k. Restrict a feasible set to obtain compatible rows within budget. In the other direction, a finite row sum provides simultaneous minimizers whose disjoint union realizes that cost and is feasible.

## Falsifier

A feasible set with incompatible rows, a finite compatible assignment whose minimizing sets fail a product constraint, or a difference at any finite budget defeats the proposed equality.

## Evidence

| Source clause | Lean counterpart |
| --- | --- |
| Finite simple G and H with arbitrary U, including empty and full | `hierarchicalProduct G U H` on `V × I` |
| Definition 3.1 using the existing generator and neighborhood conditions | `Feasible` and `adjacencyEntry` |
| Simultaneously realized marked rows | `Row`, `signature`, `rowCost`, `factorRows` |
| All four product constraints | `Compatible`, via the four count decompositions |
| All natural k, a, b and B with a ≤ k and b ≤ k | `budget_iff` |
| Exact optimized entry in ENat, including infinity | `adjacencyEntry_eq_tableEntry` |

The Lean domain includes k = 0 and admits empty and disconnected factors. Equality at all natural bounds also determines the extended-natural value when no finite bound holds. [Lean source](../D5/S3/Combinatorics/Graph/Distances/HierarchicalProductAdjacencyTable.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/HierarchicalProductAdjacencyTable.md)

## Triage

Tier 1, the hierarchical-product clause of the published question. The construction gives an exact finite optimizer and settles that clause for every marking and every permitted threshold. [Literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md) · [Issue #46395](https://github.com/the-omega-institute/trureturing/issues/46395)

The source-bound Reg binding for `adjacencyEntry_eq_tableEntry` validates. The registration of `budget_iff` has compiled proofs for the exact source-equivalence bridge, variation, sensitivity and observational dependence. Its source-binding certificate remains unresolved under §3.9. The checker reports `IE-C050 ClosedTruthReadout` with `reason=forbidden_dependency`, `rule=source.unsafe_or_external` and `site=Nat.pow`. The remaining obligation is an accepted binding for the full budget statement under an enrolled template. [Issue #46395](https://github.com/the-omega-institute/trureturing/issues/46395)

## ASSUMED-UNVERIFIED

Running-time bounds and publication priority beyond the recorded literature and repository search remain unverified. [Issue #46395](https://github.com/the-omega-institute/trureturing/issues/46395)
