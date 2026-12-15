---
slug: basic-potocnik-2026-shape-l-nonattainment
bibkey: basicpotocnik2026twoedgeorbits
doi: 10.48550/arXiv.2612.18646
url: https://arxiv.org/abs/2612.18646v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Brooks/Cuts.exists_unreachable_of_notConnected
---

# Nonattainment of the least prime divisor in shape (L)

## Problem

> We do not know whether the bound p(d) can be attained by a graph of shape (L).
> It may thus be worth determining the smallest possible vertex-connectivity
> of a d-valent graph of shape (L).

Bašić and Potočnik ask this in §6, printed page 15 of arXiv:2612.18646v1.
This dossier addresses the composite-degree attainment question. For every
composite integer $d$, every finite connected simple $d$-regular graph $G$
of shape (L) satisfies $\kappa(G)\ge p(d)+1$, where $p(d)$ is the least
prime divisor of $d$. Shape (L) uses the full automorphism group. It has
two vertex orbits $U,W$ and two unordered edge orbits, one inside $U$ and
one between $U$ and $W$. The statement covers both versions (L1) and (L2)
of Lemma 7. [Original question](https://arxiv.org/html/2612.18646v1#S6.p2.1) · [Issue #44420](https://github.com/the-omega-institute/trureturing/issues/44420)

## Motivation

Below the common degree, a minimum cut leaves two mutually unreachable
survivors. The `CutReach` relation after deleting that cut gives one
survivor's component, from which a fragment is extracted. In the regular
shape (L) setting there is a nonneighbor, so deleting a vertex's $d$
neighbors gives a disconnecting cut. Deletion leaving at most one
survivor costs at least $d$, so allowing that convention in Lean
preserves the paper's connectivity. [Minimum separators and cut reachability](../D5/S3/Combinatorics/Graph/MutualVisibility/Connectivity.lean)

## Gap

Theorem 2, Case I gives the bound $p(d)$. Corollary 3 gives
$\kappa(G)=d=p(d)$ at prime degree whenever a shape (L) graph exists.
The regular hub graphs of §5.2, Proposition 16, give composite-degree
attainment in shape (P) by taking $q=p(d)$ in Theorem 4(i).
Shape (L) requires transitivity on the edges inside $U$, which puts an
additional constraint on equality. [Proposition 16](https://arxiv.org/html/2612.18646v1#Thmtheorem16) · [Theorem 4(i)](https://arxiv.org/html/2612.18646v1#Thmtheorem4)

## Route

Assume $\kappa\le p(d)$. Each atom has size greater than $d/2$ and
cannot fit in one atom boundary of size $\kappa$. Atom containment then
excludes every boundary vertex from all atoms. Crossing-edge transitivity
excludes crossing edges within atoms. Regularity rules out atom vertices
in $W$, so the atoms partition $U$.

At each vertex in $W$, the neighbor intersections with atoms have the
same positive size $t$. At a vertex on an atom boundary at least two
atoms contribute, so there are $k\ge p(d)$ such intersections and
$d=kt$. For an atom of size $a$, the common positive number $r$ of
crossing neighbors of each atom vertex satisfies $ar=\kappa t\le d$.
Since $2a>d$, we have $r=1$. The internal degree $d-1$ and $a\le d$
force a clique of size $d$. Cancelling $t$ gives $\kappa=k=p(d)$
and $t\ge2$. Some clique edges share the same unique neighbor in $W$
and some have different unique neighbors. This invariant contradicts
the single unordered orbit on internal edges. [Fragment and counting sources](../Library/GraphMetrics/basicpotocnik2026twoedgeorbits.md)

## Falsifier

A finite connected simple composite-degree regular graph of shape (L)
with connectivity at most $p(d)$ would refute the scoped proposition.
An automorphism moving a degree-four matching vertex to an independent
vertex, or any failure of the stated degrees, orbits or size-three cut,
would invalidate the degree-four construction.

## Evidence

`D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.minFac_add_one_le_vertexConnectivity`
is the universal inequality. The same module's `exists_degree_four_shapeL`
certifies the sharp instance. Join two disjoint edges to an independent
set of three vertices. The matching and crossing edges have three and
one common neighbors, respectively. This distinguishes the matching
vertices intrinsically. Matching symmetries and independent-set
permutations give the required orbit transitivity. Deleting the three
independent vertices gives the upper bound of three, and the universal
inequality gives the lower bound. [Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.lean)

## Triage

The typed Scribe resolution records the composite-degree nonattainment
clause as proved and binds it to the frozen lower-bound theorem. The same
module certifies sharpness at degree four.

## ASSUMED-UNVERIFIED

The exact minima at composite degrees greater than four remain open
here. Literature priority beyond the versioned paper and the screens
recorded in the preregistration remains unverified. [Issue #44420](https://github.com/the-omega-institute/trureturing/issues/44420)
