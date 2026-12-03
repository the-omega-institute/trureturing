---
bibkey: przytyckisilvero2024khovanov
authors: Józef H. Przytycki; Marithania Silvero
year: 2024
title: Khovanov homology, wedges of spheres and complexity
doi: 10.1007/s13398-024-01594-z
url: https://arxiv.org/abs/2305.18648v1
claim: Section 9.1 conjectures that the first nonzero framed quantum row of a link of braid index at most four has one of the graded group shapes in Corollary 1.6.
strata_touched:
  - D5/S3/Topology/FourBraidKhovanovCube
  - D5/S3/Topology/FourBraidKhovanovHomology
  - D5/S3/Topology/FourBraidKhovanovResolutions
  - D5/S3/Topology/FourBraidKhovanovCounterexample
license: citation-only
triage: anchor
---

# Khovanov homology, wedges of spheres and complexity

## Verified locator

DOI: 10.1007/s13398-024-01594-z

Source: https://arxiv.org/abs/2305.18648v1

Corollary 1.6, Remark 2.1 and Section 9.1 appear on pages 3, 5
and 36–37 of arXiv v1 and on pages 3, 4 and 32 of the published PDF.

## Scope and conventions

Corollary 1.6 allows the potential extreme framed quantum row of a four-strand
braid diagram to vanish or to have graded group $\mathbb Z$ or
$\mathbb Z[k]\oplus\mathbb Z^r[i]$ with $1\le r\le 3$ and $k\ge i$.
Section 9.1 asks for the same graded list at the first nonzero quantum row of
the link. Corollary 9.2 applies the diagram bound to a Khovanov B-adequate
four-strand presentation.

The closure of the four-strand braid with signed generator indices
$(1,2,1,1,-3,2,2,-3,2,1,2)$ has highest nonzero unreduced integral quantum
row at normalized degree $J=17$. This row has rank two in degree $I=5$
and rank one in degree $I=6$, with zero groups elsewhere. Its potential
top is at $J=21$, and the rows $J=21,19$ are acyclic over $\mathbb Z$.
The computation uses the signed resolution cube with the multiplication and
comultiplication of $\mathbb Z[X]/(X^2)$.

The braid has writhe $w=7$. With the grading conversion in Remark 2.1,
$i=w-2I$ and $j=3w-2J$, the first nonzero framed row is $j=-13$.
Its singleton lies in degree $-5$, and its rank-two group lies in degree
$-3$. The ordered summands in Corollary 1.6 put the singleton in the
greater of the two distinct framed degrees. The displayed four-strand
presentation supplies the braid index upper bound in §9.1.

The signed word was selected using the LinkInfo entry `L11n294{0,0}`
in `database-knotinfo` version 2026.11.2. The homology computation uses the
word itself. The periodic closure of its resolution slices gives the circles,
and integral elementary row and column operations certify the relevant
differential images. An independent crossing-port construction gives the
same result. The bounded citing-literature comparison found no explicit
settlement. The database supplies the braid and earlier tabulated group data.
Lipshitz and Sarkar include the link name `L11n294` in their earlier
Steenrod-square computations. Historical priority remains unverified.

- [ArXiv v1](https://arxiv.org/abs/2305.18648v1), pp. 3, 5, and 36–37.
- [Published version](https://doi.org/10.1007/s13398-024-01594-z), pp. 3, 4, and 32.
- [LinkInfo dataset distribution](https://pypi.org/project/database-knotinfo/2026.11.2/).
- [Lipshitz–Sarkar, arXiv:1204.5776v3](https://arxiv.org/abs/1204.5776v3), Table 1, p. 43.


## Split decomposition for the bipartite circle-graph conjecture

The conjecture that independence complexes of all circle graphs
are wedges of spheres appears as Conjecture 1.3. Bakshi et al.
clarify that each connected component is allowed to be a wedge.
Bolognini and Sentinelli refute even this componentwise statement
in §5.3 using a torus, and give integral torsion in Example 6.2.
Their Conjecture 5.8 retains the bipartite question. The earlier
announcement of that bipartite result was withdrawn.
[Componentwise convention](https://arxiv.org/html/2412.01125)
[Torus and bipartite conjecture](https://arxiv.org/html/2611.40239v1#S5.SS3)
[Withdrawn preprint](https://arxiv.org/abs/2302.02527v3)

A minimum-order counterexample in a hereditary graph class is
connected and split-prime. For a split with cross edges
$A_0\times B_0$, write $X,Y$ for the independence complexes
on its two sides and $X',Y'$ for the complexes after deleting
$A_0,B_0$. The split complex is $(X'*Y)\cup(X*Y')$.
The two mapping cones of the inclusions $X'\subseteq X$ and
$Y'\subseteq Y$ come from adding one marker vertex on each side.
Each is an independence complex of a smaller induced graph.

When both smaller complexes have vertices, collapsing the two
basepoint cones presents the split union as a suspension. The
quotient of the full smash by the corresponding union of smashes
is $(X/X')\wedge(Y/Y')$. Its cofiber sequence gives free homology
when the six smaller complexes are componentwise wedges. The
two inclusion maps and the cofiber connecting map supply
spherical generators. Products of components away from both
quotient basepoints contribute classes in the image of the full
smash, so they do not contribute to the connecting map.
The resulting suspension is a wedge of spheres. The proof also
treats empty deletion complexes and gives the sphere ranks.
[Split theorem and full proof](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7307537837)

When the neighbors of each vertex in one color class are intervals
in a fixed linear order of the other class, the independence
complex is contractible or a single sphere. It is the suspension
of the union of the simplices on the complements of those intervals.
After removing redundant intervals, the leftmost interval gives
one simplex and the others form a cone. Their intersection gives
the same problem on a shorter ordered ground set.
[Interval recursion](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7307789977)

## Circular-convex fundamental graphs

Suppose one shore of a graphic fundamental graph has a cyclic
order in which every neighborhood from the opposite shore is
an interval. Same-shore domination folds leave an isolated
vertex, a matching, or an even cycle. In particular the
independence complex is contractible, one sphere, or a wedge
of two spheres of the same odd dimension.

An irreducible circular-interval family has one interval
starting and ending at each position and all intervals have
the same width. Deletions of tree and cotree vertices are
contractions and deletions in the represented graphic matroid.
In a graphic regular band of width at least two, intersecting
consecutive fundamental paths forces every cyclic pair of
tree edges to be incident. Removing an internal edge would
disconnect the remaining linear list, so the tree is a star
and the width is two. Every spanning tree of a wheel gives
such a circular order by listing the selected rim blocks and
their spokes. The four-rim wheel certificate has neither a
split nor a linear interval order on either shore.

The circular-arc nerve and regular-band homotopy calculations
have earlier sources. The graphic restriction strengthens the
conclusion to at most two spheres. The full bipartite conjecture
remains open.
[Adamaszek et al., circular-arc nerves](https://arxiv.org/abs/1410.4336)
[Nilakantan–Shukla, regular cyclic bands](https://arxiv.org/abs/1709.04789v1)

A minimum-order graph with independence homology torsion in
a hereditary class also has no adjacent two-vertex separator.
On each side of such a separator, the two link images and their
sum are primitive because their cokernels embed in homology
of proper induced subgraphs. A common coordinate basis for the
two images gives primitivity after tensoring across the join.
The global two-cone exact sequence then forces free homology.

[Proofs, exact wheel certificate and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7337237989)

## Stable sphere decompositions across adjacent separators

If every proper induced subgraph has an independence complex
whose reduced suspension spectrum is a finite wedge of sphere
spectra, an adjacent two-vertex separator gives the same
conclusion for the full graph.

The local double-cone sequences stably lift a pair of link
classes with the same image to two stable maps whose composites
into the local base agree. Smashing the two local pairs produces
the common-image generators for the global join. The local
single-cone sequences lift the separate link kernels. Together with
the global base, these lifts give a basis of integral homology
represented by stable spheres. Stable Hurewicz detects the
bounded-below cofiber of the resulting homology equivalence.

This excludes adjacent separators in any minimum-order stable
counterexample in a hereditary class. The ordinary homotopy
assertion in Conjecture 5.8 remains open.
[Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7337633389)

## Stable criterion for once-subdivided graphs

For a finite simple graph with at least five vertices and an
edge, the independence complex of the once-subdivided graph
is a wedge of spheres exactly when the reduced suspension
spectrum of the original independence complex is a wedge of
sphere spectra. Csorba identifies the subdivided complex with
the suspension of the combinatorial Alexander dual. The flag
homology bound gives enough connectivity to lift stable sphere
classes by Freudenthal, except possibly in the top degree for
even order. In that degree the component indicators have
explicit spherical representatives from joins of two simplex
boundaries.

This recovers the one-sided degree-at-most-two case of the
bipartite circle-graph conjecture. Cabello–Jejčič characterize
once-subdivided circle graphs via outerplanarity, and
Przytycki–Silvero already prove the nonnested conclusion.
[Csorba, Theorem 6](https://doi.org/10.37236/77)
[Cabello–Jejčič, Lemma 1](https://arxiv.org/abs/1603.08974)
[Przytycki–Silvero, Remark 5.3](https://arxiv.org/abs/1608.03002v1)
[Stable criterion and complete proof](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7337086281)

## Branching double-star spanning trees

For integers \(m,n\ge3\), take a cycle on \(m+n\) leaves, join
the first \(m\) leaves to one center and the remaining \(n\)
to a second center, join the centers, and add the chord between
the first leaves at the two centers. Mark the internal double
star as the spanning tree. The planar graph is 3-connected
and the fundamental graph is split-prime, with circular-interval
neighborhoods on neither shore.

The fundamental graph is obtained from \(K_{3,3}\) by replacing
two disjoint edges with paths of lengths \(2m-1\) and \(2n-1\).
Csorba's subdivision suspension and the elementary folds
give its exact homotopy types, always contractible or wedges
of at most three spheres. If both parameters are odd, the
marked-tree complex fails nonpure shellability. If both are
multiples of three, the central-edge deletion/link inclusion
induces a nonzero integral homology isomorphism in the sphere
degree. The example with both parameters three has a collapsible
marked-tree complex despite the nonshellability and essential
attachment. This rules out universal shellability of that
complex and blanket stable nullity of these inclusions.
[Proof, residue table and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7367152778)

## Simplicial vertex reductions in the marked plane graph

For a plane graph with a marked spanning tree, a degree-three
simplicial vertex admits exact homotopy reductions for each of
its three possible tree degrees. At tree degree one, fold the
cotree edges whose triangular alternative is already present.
When both other triangle sides are tree edges, the new
fundamental path is a threefold subdivision of an edge between
these tree vertices. Csorba's suspension formula and Engström's
simplicial-vertex decomposition then give a double suspension
of a wedge of two smaller independence complexes. At tree
degree two, a row fold followed by a leaf reduction gives a
suspension. At tree degree three, the triangle cuts off a
six-cycle, so the result is a join with two circles wedged at
a point and with the fundamental complexes on the three
induced vertex sides.

Consequently every spanning-tree marking of a planar graph
obtained from a wheel or cycle by successive simplicial
vertex additions with at most three earlier neighbors has
the wedge property. The induction uses simple contractions
and induced restrictions, with loops and parallel edges
treated by the cone, fold and leaf formulas. The same local
reduction applies on the planar dual side.

A single basis exchange in the planar matroid of \(K_4\)
changes the homotopy type from two circles wedged at a point
to one circle. These computations also give a split-prime
example with neither shore circular-convex.
[Engström, Theorem 3.7](https://arxiv.org/abs/math/0508148v1)
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7367319238)

## Separating triangles and stable sphere wedges

For a marked plane graph with spanning tree \(T\), write \(J(G,T)\)
for the complex of forest-edge subsets whose components are
induced subgraphs. A separating triangle \(Q\) divides \(G\)
into \(G_1,G_2\). Put \(R=E(T)\cap E(Q)\) and
\(E_i=(E(T)\cap E(G_i))\setminus R\).
For \(D_i=J(G_i,E_i)\) let \(A_i^s\) be the link of the
triangle tree edge \(s\) in \(J(G_i,E_i\cup\{s\})\).
There are at most two such edges and no face containing both.
The exact gluing is
\[
J(G,T)=(D_1*D_2)\cup
   \bigcup_{s\in R}s*(A_1^s*A_2^s).
\]
All local subcollections of these cones are smaller marked-forest
complexes. Their component restrictions and contractions are
planar, keeping forbidden singleton constraints from parallel
edges.

The two-map stable join lemma uses the actual link inclusions
and the single- and double-cone cofibers. Primitivity of the two
images and their sum gives a common direct-sum basis in integral
homology. For the intersection of the two images, the local
double-cone boundary supplies genuine stable lifts of the
difference of preimages. Smashing those lifts with representatives
in the other factor yields stable spherical generators of the
global homology kernel. The resulting global cofiber has a
finite wedge of sphere spectra whenever the smaller spaces do.
The integral torsion-freeness conclusion also follows without
the stable lifts.

A minimum counterexample to the stable sphere-wedge assertion,
or to integral homology freeness, has no separating triangle
in either the primal or dual graph after the split reduction.
Every spanning-tree marking of a planar graph assembled from
wheels and cycles by full clique sums of order at most three
therefore has a stable sphere-wedge fundamental independence
complex and torsion-free integral homology. The family includes
cones over polygon quadrangulations with arbitrary markings.

Compatibility at three ports requires more information than
pairwise coordinate bases. In a marked \(K_4\), three deletion
inclusions have homology images \(\mathbb Zp,\mathbb Zq,
\mathbb Z(p-q)\) in \(\mathbb Z^2\). All pairs have primitive
coordinate normal forms but the three lines do not admit a
common coordinate basis. The general ordinary homotopy
conjecture remains open.
[Stable relative-map proof and examples](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7369533844)

## Ordinary wedges for rooted cactus branches in plane cones

Let \(H\) be a nonempty outerplanar graph and \(G=h*H\)
its cone, with prescribed spanning tree \(T\).
If each component \(B_i\) of \(T-h\) induces a cactus in \(H\),
including the tree case, the fundamental independence complex
is contractible or an ordinary wedge of spheres.

Write \(r_i\) for the unique root in \(B_i\) adjacent to \(h\)
along \(T\), and \(t_i=hr_i\). A cotree spoke to a vertex at
depth one from \(r_i\) has neighborhood \(\{t_i,r_i u\}\).
Its neighborhood is contained in those of deeper spokes and
cross-branch cotree edges ending at nonroots. The corresponding
domination retractions remove these latter vertices.
The retained graph consists of the once-subdivided graph
\(H[\{r_i\}]\) with branches attached at their respective
single vertices \(t_i\). Each attached branch comes from the
marked cone over \(H[B_i]\), with only root-depth-one spokes
retained. The cactus block decomposition, degree-two
independence-complex results, and ordinary split closure
with their hereditary hypotheses give the wedge assertion.

This covers every hub-distance-at-most-two spanning tree
on a cone over a polygon quadrangulation. It also covers
deeper markings. In an explicit family of cones over
quadrangulated polygons with \(k\geq2\) faces, the specified
marking gives \(\Sigma^2\operatorname{Ind}(P_{4k-5})\),
which is contractible for \(k\equiv0\pmod3\), and a sphere
of dimension \(\lfloor4k/3\rfloor\) otherwise.
The general all-markings ordinary conjecture remains open.
[Rooted branch proof and exact examples](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7370613762)

## Every spanning-tree marking of an outerplanar cone

Let \(H\) be any nonempty finite simple outerplanar graph,
and let \(G=h*H\). For every spanning tree \(T\) of \(G\),
\(\operatorname{Ind}(F(G,T))\) is either contractible or
homotopy equivalent to a finite ordinary wedge of spheres.

The earlier relative domination folds reduce the graph to
the once-subdivided root graph with rooted branch complexes
attached at single vertices. The rooted elimination lemma
now permits an arbitrary marked outerplanar branch. An
outerplanar ear away from the root gives a leaf suspension,
a domination fold, or the threefold-subdivision formula in
the protected triangular case. Contractions retain the
potential forbidden singleton constraints from parallel
edges. The induction establishes the three actual root
spaces needed in the ordinary gluing lemma. This removes
the earlier cactus hypothesis and covers every marking
of every cone over a polygon quadrangulation, including
hub-leaf markings with a noncactus branch.

[Rooted elimination and ordinary homotopy proof](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7373600341)

## All markings of cycle bipyramids and prisms

For \(n\geq3\), let \(B_n\) be the plane bipyramid with rim
\(C_n\) and two nonadjacent hubs on opposite sides of it.
For every spanning tree \(T\), the complex
\(\operatorname{Ind}(F(B_n,T))\) is contractible or an ordinary
finite wedge of spheres. Planar fundamental-graph duality
gives the same theorem for every marking of the prism
\(C_n\square K_2\).

The proof classifies the rim intervals of the spanning tree.
Domination retractions, leaf suspensions, and length-three
path contractions handle the interval cases. When the hub
spokes meet at the same rim vertex and both hub colors
remain, the star-cluster suspension is a path independence
complex with a specified maximal facet removed. A retained
leaf cone supplies the nullhomotopy of the puncture's
attaching map. This completes the ordinary calculation.
For \(n\geq4\) the bipyramids are 4-connected, lack separating
triangles, and have no universal vertex, so this family
goes beyond the preceding cone and triangle reductions.
[All-markings proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7374871002)

## Essential attachments across Hamiltonian strips

For each integer \(a\geq0\), put \(n=3a+4\). In the plane
bipyramid \(B_n\), the Hamiltonian cycle
\(h,v_0,b,v_1,\ldots,v_{n-1},h\) gives two triangulated
polygons whose weak duals are paths. Select the spanning tree
consisting of all \(h\)-spokes and \(bv_0\). The cotree diagonal
\(f=v_0v_1\) supports an ear on the side containing the tree.
The actual deletion/link cofibration for this marking is
ordinarily homotopy equivalent to
\[
S^{2a+2}\longrightarrow S^{2a+2}\vee S^{3a+2}
                  \longrightarrow S^{3a+2},
\]
with first map the inclusion of a primitive summand. All three
spaces in the diagram for the single polygon containing the tree
are contractible. Complementary planar duality preserves the
diagram in the comb-marked prism.
The maps follow from the explicit fundamental-path neighborhoods,
ordinary folds, leaf suspensions, and the punctured-fan calculation.
Hurewicz identifies the attaching map in its first homotopy degree.
This supplies an obstruction to blanket null-ear restoration even
when both sides are strips. Conjecture 5.8 remains open.
[Complete construction and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7376540809)

## Ordinary wedges under full wheel clique sums

Let \(G\) be a connected planar graph with an edge, generated by
wheels, cycles, \(K_1\) and \(K_2\) under full clique sums of order
at most three, retaining the common clique edges. For every spanning
tree \(T\), \(\operatorname{Ind}(F(G,T))\) is contractible or an
ordinary finite wedge of spheres, including \(S^0\).

The marked-forest separator diagram gives an ordinary Alexander-dual
cofiber. For two marked boundary edges, its map is the suspension pinch
followed by the two actual local dual maps smashed across the sides,
with opposite signs. A leaf wheel has pure local single-port cofibers
and single-sphere-or-contractible packages when two ports are marked.
The resulting cancellation reduces the global cofiber to the opposite
side's smaller ordinary spaces. Wheel contractions retain their parallel
edge constraints and the induction allows the required induced restrictions.
This establishes the ordinary class theorem beyond the earlier stable
claim, including arbitrarily large assemblies with different wheel hubs.
The general planar conjecture and triangle-deleting 3-sums remain open.
[Full ordinary gluing proof and review](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7377647253)

## Triangle-deleting sums and marked boundary conflicts

Glue two plane wheels with rim lengths at least four along facial
triangles and delete all three common edges. For every global spanning
tree, the resulting fundamental independence complex is contractible
or an ordinary finite wedge of spheres. The explicit planar dual is
either a wheel with two parallel spoke pairs or a full triangle sum
of two wheels with a parallel common edge. The full-clique-sum theorem
and complementary dual markings prove the assertion.

For general deleted-triangle sums, the marked-forest connectivity
partitions have types (1,3), (2,2), and (3,1). The exact forbidden-path
complex is a union of local constraint-and-quotient complexes with
respectively five, four, and five terms. Boundary connectivity alone
does not determine validity. The conflict graph of selected components
supplies the missing data. A prism example proves that mixed
intersections cannot always be replaced by the joined quotient state
even up to homotopy. A separate domination fold handles a degree-three
vertex with exactly two marked incident edges.
[Proofs and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7378799182)

## Iterated triangle-deleting wheel assemblies

The ordinary all-markings sphere-wedge theorem extends to every
finite legal binary assembly of plane wheels by facial triangle
identification and deletion of the three shared edges, including
composite operands. The dual multigraph retains a full wheel/cycle
clique-sum decomposition in which every degree-three vertex is
private to a wheel. The port identifications preserve this condition
and all parallel edge labels, so complementary tree duality and the
ordinary full-clique-sum theorem apply.

Every actual mixed intersection of the deleted-triangle state
diagram also has a common-tree model with exactly the union of its
forbidden paths. Adding those constraint edges realizes the actual
inclusion maps on one tree-edge ground set. General cancellation
for this diagram remains open.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7381036164)

## Degree-three reduction and planar completion

A vertex of degree three whose incident edges all belong to the marked tree admits an ordinary wedge reduction if two edges among its neighbors share an endpoint. The smaller marked minors retain the labeled connector and any original parallel cotree edge. The planar partial 3-tree assertion is equivalent to hereditary ordinary wedge closure of full planar K4 assemblies under the corresponding deletions. Moreover every such marked fundamental graph occurs as an induced subgraph of a planar 3-tree fundamental graph with contractible independence complex. The completion's ordinary homotopy type alone therefore cannot settle the hereditary assertion.
[Proofs and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7385533470)
