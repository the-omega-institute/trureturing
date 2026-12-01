---
bibkey: bjornerlutz2000poincare
authors: Anders Björner and Frank H. Lutz
year: 2000
title: Simplicial manifolds, bistellar flips and a 16-vertex triangulation of the Poincaré homology 3-sphere
doi: 10.1080/10586458.2000.10504652
url: https://doi.org/10.1080/10586458.2000.10504652
claim: Conjecture 6 asserts coordinatewise minimality and uniqueness of the 16-vertex triangulation of the Poincaré homology 3-sphere.
strata_touched: []
license: citation-only
triage: anchor
---

# Minimum triangulations of the Poincaré homology sphere

Conjecture 6 gives the coordinatewise lower bounds
$(f_0,f_1,f_2,f_3)\ge (16,106,180,90)$ for simplicial
triangulations of the Poincaré homology 3-sphere and asserts
uniqueness at equality. It is Conjecture 1.6 on printed page 18
of the accessible author dissertation. The 16-vertex example
gives the upper bound. Govc, Marzantowicz, Michalak and
Pavešić give the vertex lower bound 13 in Theorem 4.13. The
certified exclusion below raises the unconditional lower bound
to 14 for every integral homology 3-sphere with nontrivial
fundamental group.
[Author version](https://www3.math.tu-berlin.de/IfM/Nachrufe/Frank_Lutz/dissertation.pdf)
[Small-vertex fundamental groups](https://arxiv.org/html/2511.02586v1)

In a hypothetical 13-vertex triangulation, every tetrahedron has
the following link constraint. For each external vertex $x$, the
subcomplex of the link of $x$ induced by the four tetrahedron
vertices has at least two components, all contractible. If there
are two components, deleting the five vertices leaves a connected
eight-vertex complex with fundamental group $B_3$. Coning off the
remaining link attaches one loop that generates the abelianization
of $B_3$. The proof combines Alexander duality in the vertex link,
Mayer–Vietoris, van Kampen and the published group classifications
on at most seven and eight vertices. Lim uses the complementary
induced subcomplex method for the three-torus.
[Lim, vertex-link method](https://arxiv.org/html/2611.14367v1)

For two adjacent tetrahedra, the opposite edge exists and forms
no triangle with the three shared vertices. This excludes
degree-three edges. Edge degree counting and the spherical volume
of the regular 600-cell then force a degree-four edge. The six
vertices in its closed star induce that star together with the
two diagonals of the link cycle, each attached along its endpoints.
The seven complementary vertices induce a complex with free
fundamental group of rank two. Regular neighborhoods of these
two complexes give a genus-two Heegaard splitting. The local vertex-link constraints suffice to exclude the
13-vertex completion by the computation below.
[Proof and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1103)

## Certified vertex lower bound

A vertex link is a triangulated sphere with 4 to 12 vertices.
Every link vertex has degree at least four. Each face has a
vertex outside it adjacent to none of its three vertices.
Across each link edge, the opposite vertices of its two triangles
are nonadjacent in the link. Generation and filtering of the
simple spherical triangulations with plantri 5.8 give no links
on 4 to 9 vertices and 2, 7 and 45 links on 10, 11 and 12
vertices, respectively. In particular every vertex of the
putative manifold has at least ten neighbors.

For each of the 54 links, fix the tetrahedra through its central
vertex. Variables for the remaining tetrahedra obey the
disconnected-trace condition on that link, the face incidences,
the vertex and edge degree bounds, and the opposite-edge
conditions. Every triangulation would satisfy one of these CNFs.
Glucose generated DRAT proofs for all of them and drat-trim
verified each proof. The result uses the published small-complex
group classification and the complete plantri generation.
The remaining vertex cases for the Poincaré sphere are 14 and 15.
[Proof, enumeration and certificate replay](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7307243890)

At 14 vertices, the seven-vertex group classification and
Alexander duality imply that the induced subcomplexes of every
balanced vertex partition have equal first Betti number at least
two. A torus case or a first Betti number below two would give
a trivial ambient fundamental group by van Kampen and
Mayer–Vietoris. When every balanced partition is connected on
both sides, face counting forces at least 79 edges and yields a
partition whose two Betti numbers are exactly two.
[Balanced-partition obstruction](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7307313005)

## Degree-four stars at 14 and 15 vertices

If a vertex-minimal triangulation of an integral homology
3-sphere with nontrivial fundamental group has 14 or 15 vertices,
choose one with the fewest edges among the vertex-minimal
triangulations. Its minimum edge degree is four.

For minimum edge degree at least five, the possible sphere links
are the icosahedron and the 14-vertex capped hexagonal antiprism.
The 600-cell volume identity excludes the all-icosahedral case.
If an antiprism link occurs, the degree-six edges form a Hamiltonian
cycle. The link cycles along its edges are translates of one
six-vertex cycle. Of its 60 cyclic orders, exactly one satisfies
complete edge coverage and the closed triangle incidence condition.
Its first Betti number over the field with two elements is three.
[Link classification and finite check](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7307976081)

In an edge-minimal representative, the link triangle of a
degree-three edge must be present, since its absence allows a
bistellar reduction. The induced star with that triangle has the
homotopy type of a sphere. Its complement has two components
with zero first homology. The small-vertex group classification
excludes the case in which both components have at most eight
vertices. In the exceptional 15-vertex case, the isolated
complementary vertex is forced to cone off the star boundary,
which gives a closed sphere subcomplex.

At 14 vertices, at least one diagonal of the link of a
degree-four edge survives as a bare edge on the induced six
vertices. If exactly one survives, the complementary eight
vertices give a connected complex with fundamental group
$B_3$. If both survive, the complement has fundamental group
$F_2$ or $B_3*\mathbb Z$. The attachments of these complexes
remain to be determined.
[Degree-three obstruction and complementary groups](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7308071405)

## Eight-vertex trefoil cores

Consider an edge-minimal 14-vertex candidate and a degree-four
edge. The complementary eight-vertex complex collapses to a
complex of dimension at most two. In the trefoil-group case,
its pure two-dimensional part uses all eight vertices and
has either 27 edges and 19 triangles or 28 edges and 20
triangles. The edges of triangle degree three form a single
triangle or quadrilateral. Splitting along this polygon
gives a Möbius band whose boundary covers the polygon three
times. In the $B_3*\mathbb Z$ case the core has 27 edges and
the one extra edge fills the missing edge of the core graph.

When only one diagonal of the degree-four link survives in
the six-vertex induced subcomplex, the link of this bare
edge is a simple cycle in the eight-vertex complement. It
represents a generator of integral first homology and lies
in the kernel of the induced epimorphism to $A_5$.
Every epimorphism $B_3\to A_5$ has the same kernel. In the
published 27-edge core of Govc et al., Example 4.11, a
finite computation evaluates every simple cycle of length
four through eight in this quotient and in the
abelianization. It excludes the required cycle in that
graph and in all six possible extensions by its missing edge.
Thus the published core cannot occur in this branch, even
up to elementary collapses of the complement.
[Proof and exact enumeration](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7309854465)

An exhaustive check extends this exclusion to both
trefoil-group branches at fourteen vertices. The possible
patterns for the degree-three edges and the missing edge
give 1800, 1464 and 7164 labelled triangle families. A direct
exact-cardinality SAT enumeration independently reproduced
all three sets. After passing to vertex-permutation orbits
and eliminating candidates with nonzero mod-two second
homology, the edge-loop calculations exclude every
rank-one core and expansion.

For $B_3*\mathbb Z$, the one extra edge is a free generator.
The two meridians must be simple link cycles of length four
through eight that map to the identity in $A_5$ and form an
integral homology basis. Checking the epimorphisms up to
simultaneous conjugacy excludes every such pair. The check
allows the image of the trefoil factor to be proper in $A_5$.

Consequently every degree-four edge of an edge-minimal
fourteen-vertex candidate has two bare diagonals, and the
complementary eight vertices induce a complex with
fundamental group $F_2$. The resulting cut is a genus-two
Heegaard splitting.
[Proof, enumeration and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7310328831)

The complement must further collapse to a rank-two graph.
If triangle collapses terminate with a cyclic core plus one
free edge, a simple cycle that traverses that edge can map
trivially only when the two generator images lie in the same
cyclic subgroup of $A_5$. If the surviving core is simply
connected, its two free edges are the only initial nontrivial
edge labels. There can be at most two edge expansions. An
exhaustive check of their possible words and the 19 conjugacy
classes of generating pairs for $A_5$ finds no meridian basis.
Thus only the graph collapse case remains at fourteen vertices.
[Graph collapse proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7310484892)

## Tetrahedron traces at fourteen vertices

For any tetrahedron $T$, at most one outside vertex can have
fewer than two components in the trace of its link on $T$.
If two traces are nonempty and connected, coning them onto
$T$ leaves a simply connected complex. On the six vertices
the edge between the two outside vertices must be present
and lie in no triangle. Otherwise their induced complex
would have zero first Betti number. The bare edge gives a
rank-one cut with a trefoil complement. Its link would be
the same primitive simple meridian excluded by the exact
cycle check. An empty trace paired with a connected or empty
one likewise gives zero first Betti number on six vertices.
[Trace proof](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7310759164)

Call a face adjacency exceptional if the edge joining the
opposite vertices is absent or belongs to a triangle with
a vertex of the shared face. This occurs exactly when the
trace of the outside vertex on the first tetrahedron is
connected. Two distinct faces of one tetrahedron cannot
have the same outside vertex in their neighboring
tetrahedra, since that would make a three-cycle the entire
link of an edge, whose degree is at least four. Thus the
exceptional adjacencies form a matching in the dual graph.
In every spherical vertex link, at most one edge of any
face can have adjacent opposite vertices across that edge.
[Matching argument](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7310944053)

## The graph-collapse case

For a degree-four star, the eight-vertex complement $E$
has first Betti number two and every edge of $E$ belongs to
a triangle of $E$. Its graph is 3-vertex-connected after
deleting at most one vertex of degree two. Writing $e,t,f$
for its edges, triangles and tetrahedra gives
$t=e-9+f$, $e\ge19+f$, and $f\le9$. Removing the
tetrahedra by elementary collapses and completing the
graph by edge–triangle expansions gives an eight-vertex
two-dimensional complex with 19 triangles. The two simple
meridians and the quotient map persist.

An explicit eight-vertex model satisfies the homology,
group and meridian constraints of this reduction. All 126
possible pairs of meridians in that model fail the mixed
tetrahedral incidence constraints for an actual
fourteen-vertex completion. Two solvers reproduced these
exclusions and 136,884 RUP steps were checked. In the
general fourteen-vertex case, the two meridians must
intersect, and two meridians of length four must have
different supports. The disjoint case is excluded by
enumerating the link traces of their two degree-four
stars. A connected intersection would allow a single
cone to impose both meridian relations and would give
$\operatorname{KW}(\mathrm{SL}(2,5))=9$.
[Graph and mixed-link proofs with replay](https://github.com/the-omega-institute/trureturing-requests/issues/1103#issuecomment-7312107530)
