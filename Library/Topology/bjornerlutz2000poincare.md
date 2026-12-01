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
