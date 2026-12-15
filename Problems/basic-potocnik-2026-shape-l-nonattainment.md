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
This dossier addresses composite-degree nonattainment and the exact minima
at degrees four, six, eight, and twelve. For every
composite integer $d$, every finite connected simple $d$-regular graph $G$
of shape (L) satisfies $\kappa(G)\ge p(d)+1$, where $p(d)$ is the least
prime divisor of $d$. Shape (L) uses the full automorphism group. It has
two vertex orbits $U,W$ and two unordered edge orbits, one inside $U$ and
one between $U$ and $W$. The statement covers both versions (L1) and (L2)
of Lemma 7. The minimum connectivity among these graphs is three at degree
four, four at degree six, five at degree eight, and six at degree twelve. [Original question](https://arxiv.org/html/2612.18646v1#S6.p2.1) · [Issue #44420](https://github.com/the-omega-institute/trureturing/issues/44420) · [Issue #44430](https://github.com/the-omega-institute/trureturing/issues/44430) · [Issue #44468](https://github.com/the-omega-institute/trureturing/issues/44468) · [Issue #44511](https://github.com/the-omega-institute/trureturing/issues/44511)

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
the single unordered orbit on internal edges.

At degree six the composite bound leaves connectivity three to exclude.
With a separator of size three the same counts give $ar=3t$ and $6=kt$
with $k\ge2$. Thus $t\le3$. The bounds $a\ge4$ and $a\ge7-r$
force $r=1$, and then $t$ is two or three. The first case gives the
six-vertex clique and the same edge-orbit obstruction. The second
gives a five-regular induced graph on nine vertices. Handshaking
requires an even number of odd-degree vertices. [Fragment and counting sources](../Library/GraphMetrics/basicpotocnik2026twoedgeorbits.md)

At degree eight, the composite bound leaves connectivity three and four
to exclude. The counts $ar=\kappa t$ and $8=kt$ with $k\ge2$, together
with $a\ge9-\kappa$ and $a\ge9-r$, give $(\kappa,a,r,t)$ equal to
$(3,12,1,4)$, $(4,8,1,2)$, $(4,16,1,4)$, or $(4,8,2,4)$. With $a=8$
and $r=1$, the clique obstruction applies. With $r=1$ and $t=4$, the
internal degree seven forces some edge to join vertices with different
crossing neighbors. Edge transitivity forces this for every internal edge.
Odd degree gives directed-edge transitivity by counting the two directed
degrees of an orientation defined by an orbit. The seven internal neighbors
would then split into at most three equal nonempty fibers of size at most
four over the crossing-neighbor labels, which is impossible. For $r=2$,
the labels are pairs of boundary vertices. Counting their intersections
with a fixed label gives $6=6c+m$, with common edge intersection size $c$
and intersection size $m\le2$ at the unique nonneighbor. Thus $c=1$
and $m=0$, forcing eight distinct pairs from a set of four.

At degree twelve, the atom counts under $3 \le \kappa \le 5$ give
$r=1$ or $(\kappa,a,r,t)$ in $\{(4,12,2,6),(5,15,2,6),(5,10,3,6)\}$.
For $r=1$, the eleven internal neighbors of each vertex split into at most
four equal nonempty label fibers by odd-degree arc transitivity. Each fiber
has size at most six, contradicting primality of eleven. For $r>1$, the sum
of label intersection sizes against all other atom vertices is $r(t-1)$.
For pairs it is ten. The ten internal neighbors have a common intersection
size, and at most four distinct nonneighbors each contribute at most two.
The common size is therefore one and each nonneighbor contributes zero. All
labels are distinct, exceeding the number of pairs. For triples the atom is
a ten-vertex clique and its common intersection size $c$ would satisfy
$9c=15$.

## Falsifier

A finite connected simple composite-degree regular graph of shape (L)
with connectivity at most $p(d)$ would refute the scoped proposition.
An automorphism moving a degree-four matching vertex to an independent
vertex, or any failure of the stated degrees, orbits or size-three cut,
would invalidate the degree-four construction. A connected simple 6-regular
graph of shape (L) with connectivity at most three would refute the
degree-six bound. The degree-six construction requires degree six,
two vertex orbits, two unordered edge orbits, and a separating set of four.
A connected simple 8-regular graph of shape (L) with connectivity at most
four would refute the degree-eight bound. The degree-eight construction
requires the stated degree, vertex and edge orbits, and a five-vertex cut.
A connected simple 12-regular graph of shape (L) with connectivity at most
five would refute the degree-twelve bound. The degree-twelve construction
requires the stated degree, vertex and edge orbits, and a six-vertex cut.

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

The companion module proves `four_le_vertexConnectivity_of_degree_six`
and `exists_degree_six_shapeL`. The latter joins two triangles to four
independent vertices. Triangle edges have five common neighbors and
crossing edges have two. The full group therefore preserves the two
parts. Permutations of the triangles and of the independent vertices
give transitivity on the claimed orbits. Deleting the independent
vertices separates the triangles. [Degree-six Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeSix.lean)

The degree-eight module proves `five_le_vertexConnectivity_of_degree_eight`
and `exists_degree_eight_shapeL`. The witness joins two disjoint
four-vertex cliques to a five-vertex independent set. Clique edges have
seven common neighbors and crossing edges have three. This distinguishes
the clique vertices under the full automorphism group. Permuting the
cliques, their vertices, and the independent set gives the required
transitivity. Deleting the independent set separates the cliques.
[Degree-eight Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.lean)

The degree-twelve module proves `six_le_vertexConnectivity_of_degree_twelve`
and `exists_degree_twelve_shapeL`. The construction uses two copies of
$K_3 \times K_6$ and six independent vertices indexed by a triangle
coordinate and a bit. Each independent vertex attaches to the six vertices
of its coordinate in each copy. The two edge types have respectively four
and zero common neighbors. This forces every automorphism to preserve the
two vertex parts. Permutations of the copies, the product coordinates and
the bits realize all the required transitivity. Removing the six independent
vertices separates the product copies. [Degree-twelve Lean statements and proofs](../D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.lean)

The 42-vertex graph is isomorphic to row 5772 of `two_n42.g6` in Nino Bašić's
census. It has 180 product edges and 72 crossing edges.
[Census](https://graphsym.net/) · [Two-edge-orbit archive](https://atlas.graphsym.net/SmallNumberOfEdgeOrbits/two-edge-orbits.tar.bz2)

## Triage

The typed Scribe resolution records the composite-degree nonattainment
clause as proved and binds it to the frozen lower-bound theorem. The same
module certifies sharpness at degree four. The companion modules give the
exact minima at degrees six, eight, and twelve by universal bounds and connected examples.

## ASSUMED-UNVERIFIED

The exact minima at composite degrees other than four, six, eight, and twelve
are outside this dossier's proved scope. Literature priority beyond the versioned paper and the screens
recorded in the preregistration remains unverified. [Issue #44420](https://github.com/the-omega-institute/trureturing/issues/44420)
