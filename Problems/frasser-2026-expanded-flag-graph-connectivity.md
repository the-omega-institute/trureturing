---
slug: frasser-2026-expanded-flag-graph-connectivity
bibkey: frasser2026flagexpansion
doi: 10.48550/arXiv.2612.17499
url: https://arxiv.org/abs/2612.17499v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms
---

# Frasser’s Problem 4 on expanded flag graph connectivity

Carlos E. Frasser asks the following in *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*, §6.5, p. 21.

> Investigate vertex-connectivity, edge-connectivity, girth, and other structural properties of the constructed families.

The formal result addresses the three specified invariants. For every finite
symmetric $2\!\operatorname{-}(v,k,1)$ design with $k\geq 3$ and every $K\geq 1$,
the graph $G_K$ of Definition 3.1 satisfies
$\kappa(G_K)=k$, $\lambda(G_K)=\min(k+K-1,k(k-1))$, and
$\operatorname{girth}(G_K)=3$.
[Versioned paper](https://arxiv.org/pdf/2612.17499v1#page=21) ·
[Library note](../Library/GraphMetrics/frasser2026flagexpansion.md)

The Lean theorem `symmetricDesign_connectivity` uses the existing expanded
flag graph. It derives each point's degree in the incidence graph and the
block intersection property from the design hypotheses. The vertex bound
uses disjoint routes between point cliques. The edge bound is attained by
the boundary of a single clone or the boundary of a point clique together
with its flags. Three flags from one block give the girth.
[Lean source](../D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.lean) ·
[Preregistration #44347](https://github.com/the-omega-institute/trureturing/issues/44347)

Literature coverage is bounded by the search recorded in #44347.
