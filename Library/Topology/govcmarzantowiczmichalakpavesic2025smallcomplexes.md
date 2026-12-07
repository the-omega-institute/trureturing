---
bibkey: govcmarzantowiczmichalakpavesic2025smallcomplexes
authors: Dejan Govc, Wacław Marzantowicz, Łukasz Patryk Michalak and Petar Pavešić
year: 2025
title: Fundamental groups of small simplicial complexes
doi: null
url: https://arxiv.org/abs/2511.02586v1
claim: Theorem 4.8 classifies the groups realized by simplicial complexes on at most eight vertices. The introduction asks whether the Karoubi–Weibel invariant of the binary icosahedral group is ten.
strata_touched: []
license: citation-only
triage: anchor
---

# The binary icosahedral group on ten vertices

The Karoubi–Weibel invariant is the least vertex count of
a simplicial complex with the prescribed fundamental group.
The eight-vertex classification gives
$\operatorname{KW}(\mathrm{SL}(2,5))\ge9$.
[Theorem 4.8 and the question in the introduction](https://arxiv.org/html/2511.02586v1)

An explicit ten-vertex complex gives the upper bound.
Start with the tree edges $57,25,05,45,37,17,26$ on eight
vertices and the two additional edges $23,34$. After
contracting the tree, write $a,b$ for the additional edges
oriented increasingly. Add the following free
edge–triangle pairs from left to right.

    triangle 245 347 357 157 125 247 123 134 035 045 023 267 167 567 026 067 046 136 014
    new edge  24  47  35  15  12  27  13  14  03  04  02  67  16  56  06  07  46  36  01

The two simple cycles $017463$ and $0124637$ have words
$b^{-1}a^{-1}ba^{-1}b^{-1}a$ and $b^{-1}a^{-2}b^{-1}aba$.
Cone off the two cycles with separate new vertices. Under
$c=a^{-1}b$, $d=a^{-1}c$, and $h=c^{-1}d$, van Kampen's
presentation becomes $\langle c,h\mid c^3=h^5=(ch)^2\rangle$,
the binary icosahedral group. The nine-vertex exclusion below
proves that the Karoubi–Weibel invariant is ten.
[Construction, proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1135)

## Vertex links in the nine-vertex case

A hypothetical nine-vertex realization gives a two-complex with
complete graph, 28 triangles, zero reduced mod-two homology, and
a fundamental group surjecting onto \(\mathrm{SL}_2(\mathbb F_5)\).
Every vertex is incident to between nine and twelve triangles,
and at least six vertices are incident to exactly nine. The
eight-vertex deletion has mod-two first Betti number equal to the
number of incident triangles minus seven.

The rank-one deletion groups are excluded. For a cyclic factor
of order three with a bare edge, reversing at most three elementary
collapses gives at most four edges carrying the free generator.
A simple cycle that carries it with odd parity either has one
occurrence or three occurrences of mixed signs. Neither relation
allows a generating pair of the binary icosahedral group. For a
rank-one core on 27 or 28 edges, an exact replay checks each
epimorphism to \(A_5\) up to simultaneous conjugacy and finds no
odd-homology simple cycle in its kernel. A bare-edge argument also
excludes \(C_4*\mathbb Z\) among the rank-two deletions.

Every eight-vertex deletion of the full flat complex has
mod-two triangle-boundary rank at most nineteen.
[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1135#issuecomment-7313065651)

## Collapse of the rank-two deletions

In the nine-vertex mod-two acyclic reduction, every induced
seven-vertex subcomplex collapses to a graph. Its complementary
edge is contractible, so the induced subcomplex surjects on
the fundamental group by the contraction and section argument.
It has at most 13 triangles. A surviving pure core on at most
seven vertices would need all 21 edges on seven vertices and
15 triangles.

An eight-vertex pure core in a rank-two deletion would have
24 edges, 17 triangles and two additional bare edges. The
three edges of triangle degree three form a single triangle.
The exact replay finds 11 mod-two acyclic core orbits. It
checks all two-edge expansions and all projected epimorphisms
to \(A_5\), up to conjugacy. None of the 248,228 labelings
supports two simple kernel cycles that span mod-two homology
and have either empty or connected intersection. Such a pair
is required by the connected link graph of the deleted vertex.

Thus at least six vertex deletions must collapse to rank-two
graphs.
[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1135#issuecomment-7314036525)

## Exclusion of the two-collapse case

Suppose that a nine-vertex complex in the mod-two acyclic reduction
collapses to a terminal core after two triangle–edge collapses. The
core has 34 edges and 26 triangles. Correct the triangle count at a
vertex by adding its missing-edge count. Completing the graph by
elementary expansions and applying the rank-one exclusion show
that the corrected counts are nine at eight vertices and ten at
the remaining vertex.

The degree-three edges among the eight vertices of corrected
count nine form two paths, allowing isolated vertices, and
possibly one cycle of length four, five or six. The midpoint
graph and van Kampen bound the sum of the six edge degrees within
any four of these vertices by fourteen after completion. This
restricts the two missing edges relative to the paths and cycle.
The remaining edge degrees are forced by the corrected counts.

The exact search gives 97,105 mod-two acyclic candidates across
the resulting degree profiles. Contracting a spanning tree and
performing Tietze substitutions leaves 147 presentations with
two generators. Each was tested against all 2,280 ordered
generating pairs of \(A_5\). None admits an epimorphism to \(A_5\),
which any epimorphism to \(\mathrm{SL}_2(\mathbb F_5)\) would induce.
This excludes the two-collapse case.
[Proof, source code and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1135#issuecomment-7315975702)

## Nine vertices are impossible

The prior reductions leave a mod-two acyclic nine-vertex
two-complex with complete graph and a fundamental group
surjecting onto \(\mathrm{SL}_2(\mathbb F_5)\). In a terminal
triangle–edge collapse core, the corrected triangle count at
each vertex is at least nine. Its sum is \(84-k\), where \(k\)
is the number of collapses, so \(k\le3\). For \(k=3\) the
degree-three edges would form a nine-cycle or a four-cycle
and a five-cycle. In each case the four-vertex midpoint bound
requires more than three missing edges.

For \(k=1\), the degree-three graph among vertices with
corrected count nine is a union of paths. A four-vertex window
along a path must contain the sole missing edge. Completing
the degree counts and testing the \(A_5\) quotients excludes
all 93,148 acyclic candidates in the replay.
[One-collapse proof and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1135#issuecomment-7316292249)

For \(k=0\), the corresponding paths have at most three
vertices. Complementary pair and triple bounds leave 152
degree profiles. The exhaustive search with triangle-free
links visits 868,202 acyclic masks. In each case, deleting a
vertex with nine incident triangles leaves a complex that
collapses to a rank-two graph. Test the ordered generating
pairs of \(A_5\) up to simultaneous conjugation in \(S_5\)
against the relations supplied by the connected link. The
search finds zero epimorphisms. A separate enumeration using
spanning-tree presentations and Tietze elimination gives
the same exclusion.

Together the four cases prove
\(\operatorname{KW}(\mathrm{SL}_2(\mathbb F_5))=10\).
The proof uses the finite replays and the published
small-complex classification. The Lean formalization is
tracked in the same request.
[Combined proof and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1135#issuecomment-7316489326)
