---
slug: frasser-2026-expanded-flag-graph-connectivity
bibkey: frasser2026flagexpansion
doi: 10.48550/arXiv.2612.17499
url: https://arxiv.org/abs/2612.17499v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms
---

# The three named invariants in Frasser’s Problem 4

## Problem

Carlos E. Frasser asks the following in *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*, §6.5, p. 21.

> Investigate vertex-connectivity, edge-connectivity, girth, and other structural properties of the constructed families.

The formal result addresses the three specified invariants. For every finite
symmetric $2\!\operatorname{-}(v,k,1)$ design with $k\geq 3$ and every $K\geq 1$,
the graph $G_K$ of Definition 3.1 satisfies
$\kappa(G_K)=k$, $\lambda(G_K)=\min(k+K-1,k(k-1))$, and
$\operatorname{girth}(G_K)=3$.
[Versioned paper](https://arxiv.org/pdf/2612.17499v1#page=21) ·
[Library note](../Library/GraphMetrics/frasser2026flagexpansion.md)

## Motivation

Connectivity measures how many vertex or edge removals the expansion can
withstand. The expansion retains the block cliques and changes the size of
each point clique independently of the design.

## Gap

Problem 4 asks for the three invariants independently of the metric
classification in the paper.

## Route

Pair point pencils at their common block for the vertex bound. For the
edge bound, count crossing edges through split cliques and through the
unique joining blocks of cross-side point pairs.

## Falsifier

A smaller disconnecting cut, a graph without a triangle, or a design in the
stated range whose minimum cut exceeds the proposed value would refute the
corresponding formula.

## Evidence

The Lean theorem `symmetricDesign_connectivity` uses the existing expanded
flag graph. It derives each point's degree in the incidence graph and the
block intersection property from the design hypotheses. The vertex bound
uses disjoint routes between point cliques. The edge bound is attained by
the boundary of a single clone or the boundary of a point clique together
with its flags. Three flags from one block give the girth.
[Lean source](../D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.lean) ·
[Preregistration #44347](https://github.com/the-omega-institute/trureturing/issues/44347)

The source-owner Reg mirror compiles. The source bindings for
`girth_eq_three_of_block` and `symmetricDesign_connectivity` are
`declared_validated`. The following source bindings are `declared_unresolved`
and their audits remain incomplete under the §3.9 linked-issue exception.

- `vertexConnectivity_eq` reports `IE-C050 ClosedTruthReadout` with
  `reason=forbidden_dependency` and `rule=source.unsafe_or_external` at
  `Nat.decEq`. The equality readout needs an accepted link to the exact
  connectivity source occurrence and a validated binding certificate.
- `edgeConnectivity_eq` reports `IE-C050 ClosedTruthReadout` with
  `reason=unclassified_form` and `rule=source.unlinked_operand` at
  `Classical.choice`. The greatest-threshold readout needs an accepted link
  under the finite graph and threshold binders and a validated binding
  certificate.

[§3.9 disclosure for both audits](https://github.com/the-omega-institute/trureturing/issues/44347#issuecomment-7713231745)

## Triage

### What the settlement shows

Deleting the $k$ flags of a point's pencil isolates its clone clique.
Between clones of distinct points, the common block and a matching of the
remaining blocks in their pencils give $k$ internally disjoint paths. Fewer
than $k$ vertex deletions leave an intact route between surviving clones and
leave each surviving flag a route to a clone. The pencil flags thus form a
minimum vertex cut in `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.vertexConnectivity_eq`.

The edge cut isolating one clone has size $k+K-1$. The cut separating the
whole clone clique of one point together with its pencil flags has size
$k(k-1)$. Each other point contributes one crossing in its unique joining
block. The lower bound in
`D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.edgeConnectivity_eq`
makes the smaller cut minimum. For $c=min(k+K-1,k(k-1))$, deleting at most
$c-1$ edges preserves connectivity, and deleting the edges of a minimum cut
of size $c$ disconnects the graph. At $K=1$ both connectivities equal $k$. The
two edge cuts tie at $K=(k-1)^2$, and edge connectivity stays at $k(k-1)$
for every larger $K$.

If a block $b$ contains three pairwise distinct points $p,q,r$ with
$I(p,b)$, $I(q,b)$, and $I(r,b)$, their flags give a triangle. The theorem
`D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.girth_eq_three_of_block`
gives girth three for every $K\in\mathbb{N}$, including zero. The frozen theorem
`D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.symmetricDesign_connectivity`
proves all three formulas for the stated symmetric designs. The additional
structural properties invited by Problem 4 remain open in this dossier.

## ASSUMED-UNVERIFIED

Literature coverage beyond the search recorded in #44347 remains unverified.
