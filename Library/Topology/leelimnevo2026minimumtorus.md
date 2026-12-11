---
bibkey: leelimnevo2026minimumtorus
authors: Seunghun Lee, Geunho Lim and Eran Nevo
year: 2026
title: The minimum size of the 3-dimensional torus
doi: null
url: https://arxiv.org/abs/2611.15358v1
claim: Theorem A gives 15 as the minimum number of vertices in a triangulation of the three-torus. Conjecture 4.1 extends the proposed bound to arbitrary simplicial complexes with the cohomology ring of a torus.
strata_touched: []
license: citation-only
triage: anchor
---

# Vertex bounds from torus cup products

Lee, Lim and Nevo prove the 15-vertex minimum for triangulations of
$T^3$. Their Conjecture 4.1 asks for at least $2^{d+1}-1$ vertices
for a simplicial complex with the cohomology ring of $T^d$.
[Theorem A and Conjecture 4.1](https://arxiv.org/html/2611.15358v1#S4)

## Lower bound for general simplicial complexes

A finite simplicial complex carrying a nonzero triple product of
rational degree-one classes has at least fourteen vertices. At
fourteen vertices, the span of the three classes restricts with
rank at least two on every induced six-vertex subcomplex and
injects on every induced seven-vertex subcomplex.

For the lower bound, pair the span of the three classes with the
span of their degree-two products by evaluation on a 3-cycle
that detects the triple product. This is a perfect pairing. For
complementary induced subcomplexes $A$ and $B$, relative cup
products show that the degree-one restriction kernel on $A$ is
orthogonal to the degree-two restriction kernel on $B$. The two
restriction ranks therefore sum to at least three.

The Govc–Marzantowicz–Michalak–Pavešić classification implies that
on at most eight vertices, the span of products of rational
degree-one classes has dimension at most one. The only group
factor in their classification with nonzero rational degree-two
group cohomology is $\mathbb Z^2$, for which that dimension is one.
Two tetrahedra sharing a face in the support of the detecting
cycle induce a five-vertex subcomplex with first Betti number
at most one. Their union is contractible and only the opposite
edge can contribute a first homology generator. For at most
thirteen ambient vertices the complement has at most eight, so
the two restriction ranks sum to at most two.
[Small-complex classification, Theorems 3.10–3.11 and 4.8](https://arxiv.org/html/2511.02586v1)

## Balanced cuts at fourteen vertices

The seven-vertex classification and the same rank inequality
imply injectivity on both sides of a balanced cut unless both
induced sides are seven-vertex tori. In that exceptional case
their degree-one restriction kernels coincide. The
Mayer–Vietoris product formula forces two components of the
barycentric middle section to detect the same cup product.

Each such component projects onto every triangle of each torus.
Its vertices are cross edges, and every triangle requires a
vertex of the other torus adjoining all three of its corners in
the component. Each component uses at least two cross edges at
each endpoint. With just one there, the opposing endpoint
would use all seven of its edges in that component, leaving the
other component unable to project onto that vertex. Thus each
endpoint has between two and five edges in each component. A
$d$-element subset of the seven-vertex torus spans at most
$4(d-2)/3$ triangles in that range. Counting the fourteen
triangles on one side therefore forces at least twenty-five
cross edges in each component. Two disjoint sets of this size
exceed the forty-nine available cross edges. This gives the
balanced-cut conclusion for general finite simplicial complexes.

The 15-vertex construction supplies the upper bound for the
cohomology-ring problem in dimension three. The single remaining
vertex count is fourteen. The proofs and Lean formalization
targets are recorded in the request.
[Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1120)

## A bound in every dimension

Let $m(d)$ be the minimum vertex count for a nonzero $d$-fold
product of rational degree-one classes. Let $k(d)$ be the largest
integer $k$ with $\binom{k}{2}<d$. For $d\ge2$,

$$m(d)\ge m(d-1)+d+k(d).$$

In a cycle detecting the $d$-fold product, take a component of
the support connected across codimension-one faces that still
detects the product. Each component chain is a cycle because
all terms at any shared face are in the same component. Order
the simplices in the chosen component starting with one
$d$-simplex, with each subsequent simplex sharing a face of
dimension $d-1$ with one already visited.

The $j$-th new vertex after the first simplex cones off a shared
face on $d$ old vertices. At most $j$ other edges incident with
that vertex can contribute to first homology. Higher faces can
only impose relations. Thus after $r$ new vertices the induced
subcomplex has first Betti number at most $\binom{r+1}{2}$.
The cycle component must reach $d+k(d)$ vertices. Otherwise
the restricted degree-one classes would be linearly dependent
on its entire vertex set, and their alternating product could
not detect that cycle.

Stop at $d+k(d)$ vertices. The first Betti bound gives a nonzero
linear combination of the $d$ classes that vanishes on these
vertices' induced subcomplex. Extend that combination to a
basis of their span. Relative cup products force the product of
the other $d-1$ basis elements to survive on the complementary
induced subcomplex, proving the recurrence.

The base bound $m(3)\ge14$ gives $m(4)\ge21$, $m(5)\ge29$
and $m(6)\ge38$. The resulting bound for large $d$ is
$d^2/2+(2\sqrt{2}/3)d^{3/2}+O(d)$, compared with the ordinary
cup-product estimate $(d+1)(d+2)/2$.
[Ordinary estimate, Theorem 3.5](https://arxiv.org/html/1710.03333v2)
[Recurrence proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7309483144)

Frick et al. give a stronger asymptotic lower bound. A nonzero
degree-one product is pulled back from the top class of $T^d$
after clearing rational denominators. Since $T^d$ is a CW
1-type, Corollary 23 bounds $d$ by $C_1\log^2 n$ for a complex
on $n$ vertices. The explicit recurrence above supplies
numerical bounds in small dimensions.
[Frick et al., Corollary 23](https://arxiv.org/html/2609.10402#S4.SS4)

## Rigidity of translational constructions

For a finite-index lattice $L\subset \mathbb Z^d$, take the
abstract simplicial image $X_L$ of the Freudenthal triangulation
on $\mathbb Z^d/L$. Let $D=\{0,1\}^d\cup\{0,-1\}^d$ be the
oriented edge displacements together with zero. Let $N$ be
the subgroup of $L$ generated by differences of elements of
$D$ that coincide modulo $L$. Then $\pi_1(X_L)\cong L/N$.

Every edge loop lifts step by step by choosing a displacement.
Choice changes the sum by an element of $N$. Triangle moves
preserve the sum modulo $N$ by lifting the three moves to a
single triangle. Conversely, a two-edge path with steps $u,-v$
for a pair that coincides modulo $L$ projects to a backtrack.
These operations identify the map on fundamental groups from
the triangulated flat torus with $L\to L/N$.

Therefore retaining the $d$ degree-one directions requires
$D$ to inject into $\mathbb Z^d/L$, forcing at least
$2^{d+1}-1$ vertices. Injectivity also makes the map from the
flat torus a homeomorphism by uniqueness of the edge lifts at
an anchor vertex of each simplex. The residue map with weights
$1,2,\ldots,2^{d-1}$ modulo $2^{d+1}-1$ attains equality.
At equality any proper vertex identification kills rational
first cohomology. Indeed a class descending through a vertex
identification must have a displacement period function
constant on cosets of a nontrivial subgroup of the odd-order
quotient. The maximum of any nonzero linear functional on $D$
has multiplicity a power of two, which prevents such coset
constancy.
[Proof and relation to the repository's winding calculation](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7309854339)

For a centrally symmetric open convex body that covers
$\mathbb R^d$ by translations by a lattice $\Gamma$, the same
bound applies to a quotient cover indexed by $\Gamma/L$ with
injective lifts and connected pairwise overlaps. Each of the
$2^d-1$ nonzero parity classes of $\Gamma/2\Gamma$ provides a
pair of opposite neighbors, by covering a representative's
midpoint. The connected-overlap hypothesis makes their
displacements distinct modulo $L$.
[Convex-cover proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7309923299)

## Further restrictions at fourteen vertices

A hypothetical ring realization on fourteen vertices
collapses to a three-dimensional complex while retaining all
vertices. Two four-simplices sharing a tetrahedron would
violate the six-vertex rank bound, so each four-simplex
collapses along a free tetrahedral face. Every nonzero
three-cycle of the resulting complex uses all fourteen
vertices. When two adjacent tetrahedra with nonzero cycle
coefficients have no opposite edge, their six outer faces
must be completed using six distinct vertices. The link trace
of each completing vertex on the five original vertices is
one filled triangle and two isolated vertices.
[Three-dimensional reduction and attachments](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7309590849)

A vertex-minimal complex supporting a nonzero $d$-fold
degree-one rational product has minimum graph degree at least
$2d$. At a chosen vertex, gauge the $d$ cocycles to vanish on
incident edges. In its neighbor graph allow edges with zero
period vector and missing edges. If the link part of a
detecting cycle bounds in the clique complex of this graph,
its filling replaces the cone part of the cycle. The
cocycles extend across the new simplices and give the same
nonzero product after deleting the vertex. The flag homology
bound therefore applies to the allowed graph. At graph
degree $2d$ its clique complex must be a cross-polytope
boundary. In dimension three and on fourteen vertices,
the three opposite-edge loops through a degree-six vertex
form a basis of ambient rational first homology.
[Vertex removal proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7309681067)

The nine vertices complementary to two adjacent tetrahedra
carry at least two independent ambient degree-two homology
classes. In a fixed two-dimensional space of cycle
representatives with independent images, at most three
vertices can be avoided by a nonzero representative. The
proof uses the relative cup-product rule to convert the
absence of edges among avoidable vertices into full
first-homology detection on the remaining vertices. A
nine-vertex example with integral cocycles attains the
three-deletion bound.
[Nine-vertex proof and exact example](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7309854507)

## Normalization and the fourteen-vertex boundary

A pure three-dimensional complex with two tetrahedra at
every triangle and circular edge links has at least fifteen
vertices if its rational cohomology ring is exterior on
three degree-one generators. Splitting each vertex according
to the components of its link gives a collection of normal
pseudomanifolds. Their components and the vertex
identifications form a bipartite incidence graph. A cycle in
that graph contributes a degree-one class annihilated by all
degree-two classes, contrary to the perfect cup pairing.
The normalized component on which the triple product
survives therefore injects on vertices. Its Euler
characteristic is the sum of the genera of its vertex
links, so every link is a sphere. The Lee–Lim–Nevo
Euler-counting argument applies to this orientable manifold
with the torus cohomology ring.
[Proof for isolated singularities](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7311092925)

When the tetrahedron dual graph is connected, the
normalization can also split edges into their circular link
components. The induced map on chain groups has a kernel
only in degrees zero and one. The top pairing gives
surjectivity on rational first homology, so the kernel has
zero zeroth homology. The normalized Euler characteristic
is nonnegative by the link-genus formula and nonpositive
by the kernel Euler characteristic. Both vanish. The
normalization is an orientable three-manifold with the same
cohomology ring. Acyclicity also excludes parallel lifts of
an edge, so it is simplicial. The integral conclusion holds
when the original cohomology ring is integral exterior.
[Normalization proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7311172803)
[Simpliciality](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7311343987)

For a balanced vertex cut, the relative top rank is the
number of components of the normalized complementary side.
If the normalization has $r$ extra vertices, it has $r$
extra edges, and the sum of extra components over seven-sets
is at most $924r$. At fourteen vertices the corrected
Euler inequality and the Novik–Swartz bound give
$198+62q\le462r$ and $3r\le15-q$, where $q$ counts missing
edges of the original complex. When $r=1$, the single split
edge joins the split vertex to an unsplit vertex. Counting
the seven-sets that miss one neighborhood of the two split
copies makes the correction too small. The cases with two extra vertices can also be excluded.
If only one original vertex splits, its link spheres have
at least four vertices each, and one needs at least six to
prevent a flag filling. This limits a single splitting
vertex to two extra copies, whose component count is too
small. For two original vertices that split once each,
their cross edges and distinct unsplit neighbors give the
same contradiction by a finite integer count. With three
extra vertices the same count excludes two splitting
vertices. Thus $3\le r\le5$, and at $r=3$ three distinct
original vertices must split.
[Relative rank and Euler correction](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7311266640)
[Single split exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7311310352)

[Single splitting vertex](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7311904241)
[Two extra vertices](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7312007116)
[Three extra vertices on two fibers](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7312107423)

## The connected pseudomanifold case

A finite pure simplicial three-complex with exactly two
tetrahedra at every triangle and a connected tetrahedron dual
graph needs at least fifteen vertices to realize the rational
cohomology ring of \(T^3\).

For a fourteen-vertex candidate, the normalized seven-label
cuts give \(C\ge198+126q+462r-D\), where \(C\) is the total
increase in component counts on the cuts and \(D\) is the
original total count in excess of one. The induced sides in
the normalization have first Betti number at least three by
Poincaré–Alexander duality and vanishing degree-two restriction
on the original sides. The normalized Euler sum then gives the
inequality. Equality in the stacked-manifold edge bound would
kill every degree-one cup product, so \(q+3r\le14\). Counting
split copies detached from the selected unsplit vertices gives
incompatible upper bounds for all permitted fiber sizes.

The conjecture for arbitrary simplicial complexes remains
open, including complexes with branching triangle incidence.
[Proof of the connected pseudomanifold case](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7313199437)

## Primitive top-cycle normalization and branching defects

For a three-dimensional finite complex with the rational cohomology
ring of \(T^3\), any sign-respecting pairing of the face occurrences
in the primitive integral top cycle, followed by normalization, has
one tetrahedron-dual component. The oriented normal pseudomanifold
maps its integral top class isomorphically and surjects onto rational
first and second homology.

Let \(h_i\) be the respective rational homology-kernel dimensions
and \(G\) the sum of vertex-link genera. If \(m\) is the excess
tetrahedron multiplicity, \(b=2f_3(S)-f_2(S)\) for the cycle support,
and \(u=f_3(K)-f_3(S)\), then
\(0\leq G=h_2-h_1\) and \(h_2\leq m+b+u\).
When the opposite edge of adjacent tetrahedra is absent, their
complementary nine labels must detect all three ambient degree-two
directions. Coincident restriction kernels of two face-completion
vertices force a mutual edge with no triangles to the original five
labels. An exact local example verifies that coincidence is possible.
The general branching case on fourteen labels remains open.
[Proofs and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7379839261)

## Bounds on triangle branching

In the fourteen-vertex case, every triangle of the primitive
detecting cycle has at most seven supporting apices. A missing
apex edge forces at most five, and a present zero-period apex
edge forces at most six. In the six-apex equality case the
zero-period edges form three pairs and the exterior completions
use the same base pair. In the seven-apex case all apex edges
are present with nonzero period. The proof uses the six-label
rank restriction, exterior completion patterns and allowed-flag
filling surgery for the eight-apex case.
[Exact branching restrictions and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7380877172)

## Branching at most five in a support-minimal realization

Every supported triangle in a hypothetical fourteen-vertex torus-ring complex has at most six apices. A triangle with six apices and a zero-period pair admits an elementary expansion and alternative collapse that preserves the full homotopy type and all fourteen vertices while reducing the primitive cycle support by three. A six-apex triangle with nonzero mutual periods is impossible, by the exhaustive row/column completion classification. The three-common-column, repeated-column and dedicated-row cases admit cocycle-compatible link closures and potential-labeled auxiliary complexes. In the final two-dedicated-row case a relative edge-incidence map bounds the second Betti number by three, and componentwise conservation closes the four ordinary links even when their original boundaries are nonzero. The comparison cycles use at most eleven labels. Homological relations among the lifted links give zero alternating triple-cup correction cycles that delete an apex.

Consequently a support-minimal fourteen-vertex realization has maximum supported triangle incidence five. Lower branching degrees and extra ambient homology defects remain open, and the arbitrary-complex vertex interval is still 14–15.
[Seven-apex exclusion and zero-period surgery](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7381959830)
· [Complete nonzero six-apex exclusion and independent case review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7383768169)

## Lower-incidence support reduction and signed normalization correction

Choose a hypothetical realization minimizing top-cycle support, then total simplices. An inactive apex pair at a triangle with at least three supporting apices cannot have two supported internal completions, by an elementary expansion and collapse. At degree five a single internal completion also admits a support-reducing three-to-two move, and a zero-period apex edge without a supported completion has a tree link and can be removed by collapses. Thus every present apex edge at degree five has nonzero period. A missing pair forces two exterior vertices in each of the three base-pair columns. The primitive normalization admits an exact defect formula \(h_2=h_1+G=m+b+u-a-t-c\), where the last three nonnegative terms are signed-incidence ranks and the correction for ambient attachments. The full branching obstruction remains open.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7384530814)

## Complete five-apex exclusion with three common columns

Five nonzero-period supporting apices cannot share three common exterior completion columns. The actual coupled marked-triangle system closes using a second potential copy for a shared pendant, flat extensions, and a sixteen-tetrahedron correction whose coefficient is forced by the boundary. The weighted closed-link sum lifts and bounds in the resulting potential complex. Global potentials make the pulled-back cup factors exact, permitting relations involving all apices and compatible link transfers. The remaining degree-five cases have no common three-column transversal or have missing apex pairs.
[Core-lifting and transfer lemmas](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7384996411)
· [Complete exclusion and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7385892173)

## Exclusion of all degree-five missing apex pairs

In the support-minimal fourteen-vertex normal form, a degree-five base triangle must have all ten apex edges present with nonzero period. If an apex pair is missing, the two forced complementary sets of single-column exterior vertices give two actual punctured octahedral links. In the eleven-vertex core obtained by omitting the other three apices, every alternating degree-two cup cochain vanishes except possibly on three opposite-column triangles. Each actual such triangle is ambient-maximal. Its indicator is a cocycle annihilating degree-one cohomology under cup product, hence exact by the perfect torus-ring pairing. Consequently the entire ambient degree-two cohomology restricts to zero on the core, contradicting the complementary-cut rank inequality. The argument covers one or two missing matching edges. Complete nonzero-period degree-five patterns outside the common-column case, and lower branching degrees, remain open.
[Full proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7387255789)

A top-dimensional trimming lemma also permits support-minimizing surgeries after attaching flat tetrahedra. If a three-dimensional extension on the same labels preserves first and second rational homology, choose a minimal detecting cycle in the extension and retain enough additional top simplices to span the full third boundary image. The resulting torus-ring subcomplex has one-dimensional top homology and retains that detecting cycle. This converts an explicit support reduction in the extension into a valid support-minimality contradiction.
[Proof, octahedral transfer and connected-link extension](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7387267147)

## Exclusion of multiple-column exterior vertices at degree five

In the globally support-minimal all-nonzero-apex regime, every serving exterior vertex serves just one base-pair column. A multiple-column row would saturate the five exterior completion resources of its zero-period five-set. The signed boundary budget and homology-preserving support surgeries exclude each possibility, including the case of an ambient maximal triangle. When a single-column serving vertex has a zero or missing opposite-base edge, the forced pattern has exactly two exterior vertices that serve no column and a four-tetrahedron edge star. The exceptional pattern remains open.

For the two-per-column regime, an isolated singleton source patch cannot have its three choices contained in another apex's row. The rational top-dimensional trimming lemma proves the support drop for that transfer and also handles connected traces with two shared choices. As a consequence, all five-singleton isolated patterns are excluded by complementary binary words, including the repeated-word case. The unrestricted degree-five and lower-branching cases remain open.
[Full proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7388200683)

## Exclusion of the zero-opposite-base-edge configuration

Every serving exterior vertex of the all-nonzero degree-five normal form has an existing opposite-base edge with nonzero period. The earlier forced exceptional pattern with two unused column labels is impossible. Actual boundary cancellation at each ordinary apex gives a complete list of return paths between the common columns. Maximal-triangle indicators and the complementary restriction inequality handle all cases except a common-spoke configuration. In that configuration the supported chain separates into cycles on proper subsets of the fourteen labels, contradicting the one-dimensional top homology and the general triple-product vertex bound. The result covers missing and zero opposite-base edges, and missing ordinary column edges.
[Full proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7389100575)

## The all-serving two-common-column regime

For the degree-five (4,1,1) service distribution, every edge on a graph cycle must belong to a triangle, by the torus-ring degree-one multiplication pairing. This forces actual signed nonzero cross-period triangles at both common-column vertices and excludes flat exterior periods. If their mutual edge is missing or has period outside zero and the two exceptional nonzero values, the four remaining exterior labels give two exact 2+1+1 resource partitions. Distinct unique zero-neighbor labels in those partitions are impossible by actual signed boundary cancellation. This last exclusion holds whenever both partitions saturate and the common-column edge is missing or nonzero. Same-zero-neighbor and unused-label cases remain open.
[Full proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7390256978)

## Exclusion of all doubly saturated (4,1,1) cases

The common-zero-neighbor branch of the two exact 2+1+1 resource partitions is also impossible. Different positive-role sets force a single nonzero boundary term. Equal positive-role sets force the degree-two restriction rank on an eleven-label core to be at most one, whereas the complementary three-label cut requires rank at least two. Together with the distinct-zero-neighbor exclusion, this proves that no all-serving (4,1,1) configuration has both partitions saturated. Its common-column edge must exist with period zero or one of the two exceptional nonzero values, and in the latter case at most one partition is saturated.
[Full proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7390828387)

## Exclusion of the all-serving (4,1,1) zero-common-edge case

The two common column vertices cannot have a zero-period mutual edge. The six-set rank condition makes each apex's zero-spoke graph on the four remaining exterior labels a matching. Signed three-to-two support reduction preserves rational first and second homology, with top trimming preserving the torus ring. This rules out the cross-period edges that would be required by the cyclic-edge cup obstruction. The complete local theorem includes arbitrary mixed supported rows. The two exceptional nonzero common-edge periods remain to be addressed.
[Full proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7391843057)

## Complete exclusion of the all-serving (4,1,1) distribution

Every all-serving degree-five configuration with two unique common columns and four serving labels in the third column is impossible, including arbitrary mixed supported rows. The matching and signed three-to-two support reduction are independent of the common-column edge. Applying the forbidden-period lemma symmetrically forces two actual triangular cofaces of cyclic edges. Their period equations contradict the six-set restriction rank. This closes the entire (4,1,1) distribution for every status or period of the common-column edge.
[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7392322658)

## Complete exclusion of the all-serving (3,2,1) distribution

A globally support-minimal degree-five configuration with six serving exterior labels and a unique common column is impossible. Pivot the base triangle to that column. The opposite edge has an actual triangular coface by the cyclic-edge cup obstruction. Three possible coface labels force three common columns, one permits a free collapse, and two permit deletion of the opposite edge and its cofaces while retaining the detecting cycle. The resulting seven-label restriction has rank at most two, contradicting injectivity for a nonzero triple product. This closes (3,2,1) and supplies a second proof for (4,1,1). Among the all-serving distributions only (2,2,2) remains.
[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7393256724)

## Supported edge links and the all-serving (2,2,2) distribution

Every edge of a globally support-minimal detecting three-cycle has at least four supported edge-link vertices. A triangular supported link admits a signed three-to-two correction preserving first and second rational homology, followed by top-dimensional trimming. Two apices with zero-period spokes to two exterior labels joined by a zero edge force the corresponding opposite-base edges into the detecting support. Consequently each has at least four supported triangular coface labels.

The (2,2,2) all-serving distribution cannot have an exterior label serving all five apices in its assigned column. The pivot uses the maximum support incidence five and the restriction-rank obstructions. The remaining six service sets are nonempty and proper, with the two sets in each column covering all five apices.
[Independent review and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7393719897)

## Supported-incidence inequalities for the proper (2,2,2) remainder

Let \(t\) count the supported opposite-base edges and \(g\) count actual zero-period cross-column exterior edges. The supported edge-link bound and the forced support theorem give \(3\le t\le4\), \(3\le g\le12-2t\), and the refinement \(2t+g+r\le12\), where \(r\) counts cross-column pairs outside the supported opposite-base set that lack an actual zero edge. The three remaining column support counts are \((1,1,1),(2,2,0),(2,1,1)\). The full mixed-row case remains open.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7394967015)

## Exclusion of opposite-base support counts (2,2,0)

For the all-serving (2,2,2) distribution, both cases with opposite-base support counts (2,2,0) are impossible. Delete the two unsupported opposite-base edges while retaining the detecting cycle. The directed coface budget leaves at most one exceptional cross-column pair, which would have to occur in every supported three-column choice by the seven-set restriction theorem. Such a pair cannot meet every choice when all six labels serve. The remaining support counts are (1,1,1) and (2,1,1).
[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7395467821)

## Five serving exterior labels

When exactly five exterior labels serve, at most one can serve all five apices in its assigned column. This excludes the entire (3,1,1) distribution, with the unused exterior label retaining arbitrary actual periods and cofaces. It also excludes the (2,2,1) subclass with another universally serving label. The (2,2,1) distribution with four proper service sets remains open.
[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7395586983)
## Complete exclusion of the remaining four- and five-serving distributions

A degree-five base with two common serving labels necessarily has four serving labels, with distribution (2,1,1). Support-preserving deletion and the seven-label rank obstruction force both singleton opposite-base edges into the detecting support. Each has exactly four actual triangular coface labels, and their two common labels have mutual period zero. Successive base pivots force a fourth common base triangle. The two originally unused labels must then serve in incompatible columns, violating an actual triangle's period equation. This excludes the entire four-serving distribution with arbitrary unused periods and ambient cofaces.

In the remaining five-serving (2,2,1) distribution, the singleton's opposite-base edge is unsupported. After deleting it, any label serving at least two original apices cannot participate in either new column of a pivot across the singleton, by the seven-label rank bound. Both original pairs have such a label, so the pivot would have at most four serving labels, already excluded. Three serving labels are the earlier three-common-column case. Thus six serving labels are necessary.
[Full proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7396388876)

## Complete elimination of support incidence five

In the proper all-serving (2,2,2) case, let an exceptional cross-column pair be one that is neither a zero-period edge nor an actual supported opposite-edge coface incidence. Delete all unsupported opposite-base edges while retaining the detecting cycle. The seven-label rank condition forces each three-column service choice with \(k\) unsupported opposite-base edges to have at least \(k\) exceptional cross pairs.

For opposite-base support counts (2,1,1), the coface budget gives at most one exceptional pair. The two unsupported labels cannot serve a common apex, and the two choices witnessing their respective service have disjoint cross-pair sets. This gives the contradiction. For (1,1,1), all six labels serving requires at least three exceptional pairs. Equality in the coface budget forces exactly two outgoing incidences from each supported label and no reciprocal pair. Its unsupported same-column partner cannot belong to its supported link, so the four-vertex link bound gives two actual apex witnesses to both outgoing incidences. The seven-label rank condition after deletion bars two unsupported labels from sharing two actual zero spokes. Both outgoing neighbors must therefore themselves be supported, forcing reciprocity among the three supported labels. This contradicts the equality case. Along with the (2,2,0) exclusion, all remaining degree-five cases are impossible. A support-minimal hypothetical fourteen-vertex realization therefore has maximum supported triangle incidence four. The arbitrary-complex vertex interval remains 14–15.
[Full proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7396338957)

## Inactive-pair surgery at support incidence four

Choose a hypothetical fourteen-vertex realization minimizing the detecting support, then the number of supported triangles of incidence four. At a triangle with four supported apices, an inactive apex pair has no supported internal completion tetrahedron. The six distinct mandatory exterior completions force two of three formal facet coefficients to align. An elementary expansion and alternative collapse either reduce the supported tetrahedron count or preserve it while reducing the incidence-four triangle count. In the case with an extra ambient triangle, the torus-ring pairing forces a unique unused coface and hence a free-face collapse. With no supported internal completion, a present zero-period apex edge is itself outside the detecting support. The remaining one-spare missing and zero-edge configurations are unresolved.
[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7396602381)

## Degree-four column assignment and reduction of common serving labels

Every degree-four base in the support-minimal normal form has single-column exterior service and all three columns serve every apex. If a serving opposite-base edge is missing or zero, at least two exterior labels are unused, only four or five serve, and a present zero opposite edge is outside the detecting support. At a fixed inactive pair, within each selected compulsory exterior triple at its matched apex, at most one cross pair is missing or has nonzero period. Two bad pairs force a signed flat three-to-two support reduction.
[Structural proofs and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7396946123)

Among the degree-four bases choose one with the fewest serving labels. It has at most five serving labels, or it has six or seven with distributions (2,2,2) or (3,2,2) and only nonempty proper service sets. A common-label pivot restricts supported opposite-edge cofaces through the six-label rank inequality. For an unsupported common opposite edge, deletion and the seven-label rank inequality prohibit any cross label serving two original apices from serving at the pivot. The resulting count proves the stated reduction even with inactive apex pairs. The remaining distributions and lower supported incidence are open.
[Proof of the unconditional extension and common-pivot reduction](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7397127036)

## A nonzero mandatory cross edge at every inactive degree-four pair

For a degree-four inactive apex pair, select the two compulsory exterior triples and the eleven-label induced core they form with the base and the two apices. If every existing within-triple edge has zero period, alternating cup cochains are supported only on opposite-column triangles. Global single-column coverage and the final ambient-simplex minimization force all but at most one such triangle to be ambient-maximal, using unused free-face collapses. Their indicators are exact by the torus-ring pairing. Degree-two restriction to the core then has rank at most one, contradicting the complementary three-label rank inequality. Thus at least one actual nonzero within-triple edge is necessary, with the forced spare detour. At most one missing or nonzero pair occurs within either selected triple.
[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7397740979)

## Supported opposite-edge counts in the remaining degree-four distributions

Four- or five-serving bases have a complete nonzero apex graph, since an inactive apex pair would require six distinct serving labels. At minimum serving count five, the bad-opposite-edge branch is impossible, and the distribution must be (2,2,1) with four proper paired service sets and actual nonzero opposite edges. The four-serving bad-edge branch forces at least two specified detour tetrahedra into support.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7397956897)

At a proper six-serving (2,2,2) base with one unrestricted unused exterior label, at least three opposite-base edges belong to the detecting support. Weighted seven-label rank tests exclude zero or one. Exact directed-incidence enumerations and the actual spare-spoke coupling exclude both two-edge distributions. At a proper seven-serving (3,2,2) base, all seven opposite-base edges are supported. The corrected size-three-column link estimates and reciprocal counts prove this by the weighted rank test and signed boundary equations. Inactive apex pairs are allowed in both statements.
[Six-serving proof and exact certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7397957025) · [Seven-serving proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7398057864)

With exactly three singleton serving labels, all three opposite-base edges are supported. Signed exterior-link constraints exclude the one-unsupported case, completing the earlier two-unsupported rank obstruction. The all-supported coface patterns remain open.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7398164752)

## Additional degree-four restrictions on the spare and the proper five-serving case

If both mandatory triples at an inactive pair have a bad cross pair, the spare serves no column. The signed four-facet surgery also excludes supported spare service at either matched apex in the remaining configurations. In particular the seven-serving inactive-pair case cannot have bad pairs in both triples. The complementary core may still contain nonzero cup-support triangles involving the bad edge and the opposite matched apex or the other mandatory triple.
[Proof and corrected independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7398518114)

In the normalized proper (2,2,1) case with minimum serving count five, all five opposite-base edges belong to the detecting support at both the original and the common-label pivot bases. The four base/pivot labels are universal in the support graph. Exact signed detour links and seven-label restrictions give further incidence conditions with two arbitrary unused exterior labels.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7398518068)

## Cone transfer in the two noncyclic three-serving configurations

At a degree-four base with exactly three common serving labels and all three opposite edges supported, the no-arrow and outward-star common coface patterns are impossible. The signed links at two sinks yield a common four-cycle on the four unused labels. The residual one-apex boundaries are scalar multiples of this cycle and their coefficients sum to zero. A single auxiliary vertex closes the multi-apex chain on at most nine labels, with zero alternating-cup contribution from each added tetrahedron. The outward-star proof also uses the actual boundary at the source's common face and independence of the two unused diagonals to exclude supported source tetrahedra using those diagonals. The auxiliary cycle retains the original nonzero triple cup evaluation, contradicting the general fourteen-vertex bound. The directed-cycle configuration is excluded by the next result.

[Complete proofs and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7398743652)

## All-supported proper six-serving link restrictions

At a proper (2,2,2) degree-four base with all six opposite edges in the detecting support, the two reviewed conditional exclusions give at least two spare incidences, at least seven directed ordinary coface incidences in total, and at most five of the twelve cross-column pairs without a directed supported coface. The general six-serving distribution remains open.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7398744116)

## Complete exclusion of three-serving degree-four bases

In the last common-coface pattern, a directed three-cycle, the six mandatory corner faces at each apex force actual equalities among unused-label periods. Exact six- and seven-label rank tests on the simultaneous equality classes show that at least three of the four unused labels have identical actual spoke periods across all four apices. An independent analytic route rules out two source links omitting the same label and proves the same rigidity by the fifteen corner-pair tests.

Every multi-apex tetrahedron then lies on the four apices and at most one unused label. The actual signed boundary equations separate this chain from the four one-apex cones, and every apex link in those cones is a closed two-cycle. The multi-apex cycle has zero triple-cup evaluation by the fourteen-vertex lower bound. Among the four closed links, two can be made compatible on the remaining unused label: when all use it, its nonzero signed link cycle in each two-chain requires at least three neighbors among the nine vertices with fixed apex periods. There are at most three distinct compatible periods, by disjointness of the corresponding neighbor sets. An explicit double-cone extension then transfers one apex link to another, preserving the nonzero triple-cup evaluation while removing an apex. This contradicts the fourteen-vertex lower bound.

Together with the earlier no-arrow and outward-star exclusions, this proves that the support-minimal fourteen-label rational torus-ring normal form has no degree-four base with exactly three serving vertices. The minimum remaining degree-four service count is four. The four-, five-, six-, seven-serving cases and lower supported incidence remain open.

[Complete proofs, exact certificate, and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7399031027)

## Complete exclusion of four-serving bad opposite edges

In the degree-four normal form with minimum serving count four, every serving label now has an actual nonzero opposite-base edge. The flat five-label bad-edge table forces both common singleton opposite edges into the detecting support. At the two common-label pivots, actual coface exclusions yield an original unused label that is an opposite-edge coface and serves both pivots. When the common-cross period lies in the span of the two opposite periods, the seven-label restriction contradicts the required rank. Otherwise the actual coface equations rule out enough triangular cofaces of the common-cross edge to delete it from the detecting support and obtain the same rank contradiction. The argument covers all signed detour counts and both possibilities for the fourth serving label. Only the all-good four-serving distribution survives.

[Complete proofs and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7399348949)

## Common singleton support and coface restrictions at four serving labels

For a minimum-four-serving degree-four base with all serving opposite edges actual and nonzero, both singleton opposite edges are supported. Their periods are independent, and the cross edge between the singleton labels is actual, with zero period or the period forced by exactly one actual directed coface. The two simultaneous coface-and-pivot service sets among the three unused labels are nonempty and disjoint. Hence the actual coface counts of the two singleton opposite edges are ((4,4),(4,5),(5,4)). The proof uses support-preserving edge deletion, explicit pivot service rank constraints, and signed corner forcing of incompatible independent diagonals in three square links. The zero-cross and single-direction configurations remain open.

[Complete proofs and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7399585351)

## Integral branching surfaces and chambers at support incidence three

When the primitive integral top cycle has maximum supported triangle incidence three and nonempty branching locus, the branching triangles support a nonzero integral two-cycle with unit signed coefficients. Decompose the tetrahedra into chambers across incidence-two triangles. The chamber boundary map gives an exact sequence from the integral top-cycle lattice through the free chamber lattice to the second homology of the branching locus. Thus its second Betti number is at least the chamber count minus one. If that Betti number is one, the primitive chamber weights are (1,2), with the odd chamber nonorientable and the even chamber orientable with boundary.

A cocycle-compatible cone substitution with connected attachment trace and prescribed homology hypotheses strictly decreases support when the block has more tetrahedra than the boundary has triangles. It excludes the eight-vertex projective-plane suspension block with the specified orientation seam in a globally support-minimal fourteen-label rational torus-ring realization, with arbitrary ambient attachments. The support bound counts the entire substituted cone, including possible old tetrahedra. An exact twenty-vertex rational torus-ring example has primitive integral triple evaluation two, showing why the parity argument alone cannot guarantee mod-two detection. The general incidence-three configuration remains open.

[Proof, examples, and independent review with corrected support count](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7399831282)

## Complete exclusion of minimum-four-serving degree-four bases

The single directed common-to-common coface case is impossible. The two opposite links have exactly four coface labels, and the disjoint coface-service witness sets force the exact pivot resources. If the supported common-cross edge has four cofaces, the remaining service at a minimum pivot forces a zero normalized opposite period, contradicting the preceding all-good theorem.

In the zero-cross case, the reciprocal common detour tetrahedra occur at every apex. Two supported edges with identical four-label coface sets have identical square links, whose spoke-potential differences are constant. This rules out a proper reciprocal detour via an actual six-label rank obstruction. With the detour saturated, the four degree-four bases impose at least seven incidences of outside labels among six service types. Membership in the two opposite coface sets gives service capacities one or two, and at most one additional label can have fixed apex spokes. The three equality profiles of the resulting count all contradict the actual coface and common-detour equations.

Thus the entire minimum-four-serving case is excluded. In any surviving degree-four branch the minimum service count is at least five. The five-, six-, and seven-serving cases and lower supported incidence remain open.

[Complete proof and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7400416520)

## Complete exclusion of minimum-five-serving degree-four bases

The proper (2,2,1) case is the entire surviving minimum-five-serving
configuration. Its common opposite edge has four actual supported coface
labels. The supported link is a square and the two diagonal periods are
independent. The induced six-label subcomplex has the homotopy type of a
wedge of two circles, so a nonzero class from the detecting three-dimensional
space vanishes there. Capping the detecting three-cycle with a representative
vanishing on those six labels yields a closed two-cycle on the complementary
eight labels with nonzero double-cup evaluation.

The actual boundary at each apex face, and the classification of rational
cup products on seven vertices in Govc–Marzantowicz–Michalak–Pavešić
(arXiv:2511.02586v1), exclude both remaining signed configurations. The
auxiliary extension retains the nonzero triple product on fourteen labels,
which suffices for the seven-label restriction bound. This argument handles
arbitrary rational coefficients. Consequently if the maximum supported
triangle incidence is four, the minimum serving count of a degree-four
base is at least six. Minimum six/seven and incidence at most three remain
open.

[Complete proof and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7401009847)

## Exact rank-one branching cone-intersection surgery

For the signed two-chamber rank-one incidence-three normal form, the full
cone on the odd chamber is admissible at an actual vertex v whenever its
intersection J_v with the original complex is connected and rationally
H1-acyclic. The exact support reduction is r+d_v−1+2a_v, where a_v counts
overlapping even tetrahedra. Every such overlap cancels with its actual
signed coefficient. This makes additional outside apices eligible.
A smaller seam-only cone suffices if its own intersection is acyclic and
the ambient degree-one restriction to the odd chamber has rank at most
two. The proof also gives actual-edge cycle-rank bounds and complementary
cup-rank bounds without assuming that the odd chamber is flat. The full
rank-one exclusion remains open.
[Proof and independent extensions](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7401268265)

## Six-serving cap transfer and global signed-link restriction

If four vertices in an actual supported opposite-edge link span at least
four supported edges, their union with the edge has restriction rank
exactly two. Capping the detecting three-cycle with a class vanishing on
that six-set produces a closed double-cup-detecting cycle using every
one of the eight complementary labels. The corrected signed analysis
excludes isolated triangular link components by support surgery. In the
t=6 subcase, absence of every such cap forces p≥4, strengthening the
previous p≥2 bound. The cases p=2 and p=3 therefore force a cap. The
remaining common-coface cancellation and complete six-serving exclusion
are open.
[Corrected proof and independent additional theorem](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7401268773)

## Eight-label cap classification and the deletion counterexample

An eight-vertex edge subdivision of the seven-vertex torus, with its
four missing edges added as one-dimensional simplices, has fundamental
group Z²*F₄ and a full-support torus cycle. A rational three-space of
degree-one classes has rank three on every seven-label deletion and
rank at least two on every six-label restriction. Two disjoint added
edges already suffice for the counterexample. Thus R6/R7 and the
eight-vertex fundamental-group classification alone cannot exclude
complementary caps.

An eight-label cup-detecting complex under R7 has first Betti number
at most six. Equality forces an eight-vertex triangulated torus of
minimum degree at least four with all four missing edges added.
The additional actual three-coface feature of a seven-serving cap
excludes equality, giving first Betti number at most five. The signed
global coface constraints remain essential.
[Exact example, proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7401509975)

## Simultaneous cap-star overlaps

Both independent period-carrying diagonals of an actual six-label cap
star belong to the full detecting three-cycle support. Their signed links
bound in the complementary eight-label complex, with the actual vector
cap chain supplying both fillings simultaneously. If two cap stars share
five labels, their distinguished edges must meet. The proof covers
square and triangle-tail links, including two tails, through the
period constraints and a support-reducing signed five-facet subtraction.
Thus opposite-base cap stars from different serving columns cannot have
this overlap. For the octahedral pattern the three matching-edge fillings
yield three independent ambient degree-two classes, and no such simple
link can bound an actual disk in the seven-label complement. A second
fully supported octahedral cone is also excluded.
[Proof and independent extensions](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7402161077)

## Nearly complete seven-label complement of an octahedral cap overlap

For an actual octahedral overlap, the common seven-label complement is
connected and has at least 20 of its 21 possible edges. If q is the
number of missing edges, each of the three signed diagonal link support
graphs is connected and has at least 5+q vertices. The six actual
endpoint eight-sets have first Betti number at most 5−q. The proof
uses simultaneous signed link fillings and the three independent cap
pairings, rather than classification of each cap in isolation.

For ambient first Betti number three, actual outer-face completion
capacities and vertex splitting exclude the link-size pattern (7,7,6)
as well as (7,7,7). When q=1 the only possible size patterns are
(7,6,6) and (6,6,6). The corrected class-two holonomy of each signed
link detects its nonzero complementary cup pairing. Its proof uses
the free quotient of the seven-label fundamental group and the actual
endpoint spoke equations. The complete octahedral exclusion remains open.
[Proof and independent extensions](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7403404385)

## Complete one-missing-edge exclusion and rigid seven-label carrier

The simultaneous signed cap pairings strengthen the connected diagonal
link bound to n_i >= 6+q, eliminating q=1 and forcing the seven-label
complement to have a complete graph. Every actual endpoint cap has
triangle-boundary rank at least seventeen. A six-label link saturates
this rank and its cup-detecting support contains a sixteen-triangle
eight-vertex torus with endpoint degree six. The complement has exactly
the ten triangles of the punctured torus plus two triangles along its
three new edges, which form a path. Exact enumeration yields two
equivalent labeled carriers. Its six-label links are three possible
Hamiltonian cycles, all omitting the same label, with uniform signed
coefficients up to orientation. A seven-label link extends one of these
cycles by a triangular ear, and its corrected area lies on that same
basic direction. The three independent cap pairings force the three
different basic types. These results narrow the remaining complete
complement case to its coupled original signed boundary equations.
[Proof and independent audit](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7404380870)

## Complete actual octahedral overlap exclusion

In the support-minimal fourteen-label detector with ambient first Betti
number three, the two remaining complete-complement patterns are
impossible. The three basic corrected cap areas annihilate the other
matching periods. Projecting differences of the common-label endpoint
potentials onto these area directions gives six distinct triples, so at
most one common label can complete an outer face. This excludes the
(7,6,6) pattern by completion capacity. In the (6,6,6) pattern the
exceptional label must complete precisely seven faces and a common label
the eighth. The three actual signed equations at the missing-face edges
force the three mixed tetrahedra through that same common label. The
resulting supported tetrahedra form the stellar subdivision of one
tetrahedron in a suspended octahedral three-sphere. Subtracting its
fundamental cycle cancels an original supported tetrahedron while
preserving triple-cup detection, contradicting support minimality.
Independent review reproduced the exact eight-vertex enumeration, all
potential and mixed-coface tests, and the signed sphere cancellation.
The remaining general six/seven-serving non-octahedral configurations
and lower branching incidence remain open.
[Complete proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7404639868)

## Complete cap-free proper six-serving exclusion

Under the actual fourteen-label degree-four proper (2,2,2) normal form,
every supported opposite-edge count from three through six forces an
actual six-label cap star. The independently checked finite certificates
combine the exhaustive link classification, shared actual spare-spoke
cocycle equations, reciprocal tetrahedron support flags, and the R6 rank
restriction. The signed cycle coefficients may be arbitrary nonzero
rationals. The earlier exclusion of at most two supported opposite edges
completes the cap-free branch. The cap transfer gives the complementary
eight-label double-cup detecting chain and both signed diagonal fillings.
The cap-bearing and seven-serving branches remain open.

[Complete proof and independent certificate replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7406203957)

## Complete triangle carrier in an actual cap complement

The complement of any actual six-label cap has all 28 edges, and every
edge belongs to a complementary triangle. The dense carrier theorem
first forces triangle-boundary rank at least 17. A complement with a
missing or bare edge must then contain an eight-vertex torus and exactly
two extra triangles on a path of three added edges. The exact period
profiles force both exceptional cap diagonals into the original signed
link of a terminal path edge. The link cycles through those diagonals
give paths between the two remaining cap vertices, forcing a nonzero
degree-one class to restrict to a coboundary on seven labels. This
contradicts R7 and excludes both the missing-edge and bare-edge cases.

[Proof, exact arithmetic and independent reviews](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7407438909)

## Exclusion of rank-seventeen cap complements

The complete eight-label complement of an actual cap must have
triangle-boundary rank 18. For rank 17, exact enumeration reduces the
four-active-edge case to three possible maximal triangle carriers.
The detecting three-space is a hyperplane in the four-dimensional
first cohomology. For each possible annihilator line, cycles in one
original signed link have compatible vertex potentials. After dividing
their corrected areas by their periods along that line, compatible
cycles have equal vectors in every remaining case. The signed filling
forces the total period to vanish, contradicting the independent cap
pairings. The same argument allows any actual subset of the maximal
triangle carrier with the given boundary span.

[Proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7407550703)

## Exclusion of all actual caps and the proper six-serving branch

Every possible rank-18 triangle carrier also contradicts the original
signed detecting cycle. A minimum product-detecting cycle with eighteen
faces either admits a single exceptional triangle argument or normalizes
to a torus with one split vertex. In the latter case replacing the
degree-three fan preserves the triangle boundary span. Exact enumeration
of the torus carriers and a signed terminal-edge argument exclude the
remaining cases. Together with rank 17 this excludes every actual
six-label cap. The earlier cap-forcing theorem therefore rules out the
entire proper six-serving degree-four branch. The cap-free seven-serving
branch and lower supported incidence remain to be excluded.

[Proof and independent mathematical and exact arithmetic review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7407689118)

## Complete exclusion of maximum supported triangle incidence four

In the proper seven-serving (3,2,2) case, all seven opposite edges have
supported links. A Boolean model retains the actual shared tetrahedra,
the rational cocycle face constraints, and the minimum degrees of the
signed link cycles. Independent replay verifies that the absence of a
four-cycle makes this necessary model unsatisfiable. A supported
four-cycle gives an actual square cap by R6, so the cap exclusion rules
out the seven-serving case. Combined with the lower serving counts,
this excludes maximum supported triangle incidence four in the
support-minimal fourteen-label normal form. The remaining branch has
supported triangle incidence at most three.

[Complete proof, exact certificate replay and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7407956697)

## Incidence-two normalization with ambient attachments

In the incidence-two case, let the detecting support be the pure
subcomplex on the supported tetrahedra. If its inclusion into the
ambient complex is injective on rational second homology, normalization
gives a manifold with the rational torus ring. The normalization can
still leave extra first homology in the support. Accounting for that
defect in the Euler sum makes the seven-label cut inequalities exclude
the fourteen-label case. This allows unused ambient edges and triangles
and rules out every incidence-two candidate without unused tetrahedra.
When exactly one second-homology direction is killed, the normalization
has three possible profiles. A single actual tetrahedral attachment can
have an incoherent lifted boundary in one of them.

[Proof, first attachment defect and independent verification](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7408235135)

## The minimum even-dual degree and small rank-one seams

In the two-odd/one-even chamber form, no even tetrahedron has three or
four branching faces. Its signed edge links force at least 33 incidences
of outside labels across its six edges. The six-label rank bound allows
at most 33, and equality gives a parity contradiction at the vertex
opposite the sole internal face. Every stacked spherical seam is
excluded by comparing the original even chamber to its stacked ball.

An octahedral seam is excluded even when its antipodal edges are all
present with no incident triangles on the seam labels. In this case the
eight outside labels must each complete three branching faces. Their
three-edge paths in the signed links require another supported edge,
which conflicts with the rank bounds or with the isolated seam label of
the second outside vertex. Thus a spherical seam has at least seven
labels in this rank-one case.

[Proofs and independent reviews](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7408610211)

## Exclusion through five even tetrahedra

In the rank-one incidence-three chamber form, the only possible chamber
of five even tetrahedra is the fan around the pole edge of a pentagonal
bipyramid. Every odd coface of its ten branching triangles would use an
outside label. The four-edge cap obstruction restricts the completed rim
edges in each pole color to a matching. The seven-label rank bound then
limits the total number of odd cofaces to sixteen, below the required
twenty. The even chamber therefore has at least six tetrahedra.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7408944341)

## Six even tetrahedra and dual girth

The even tetrahedron dual has girth at least five. A dual triangle
admits a signed three-to-two support reduction. A chordless square
gives an actual four-edge cap. With six tetrahedra the dual is a
six-cycle, and the chamber is either a hexagonal fan or a cone over
an octahedral annulus. Both require more odd seam cofaces than the
outside labels can supply. The even chamber has at least seven
tetrahedra in the rank-one incidence-three form.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7409125812)

## Exclusion of a one-dimensional incidence-two attachment defect

In the incidence-two form, the original edge links have no three- or
four-cycle components. If the kernel of the support-to-ambient second
homology map has dimension one, the resulting minimum-degree-five
normalization has no split vertices and at most one split edge.
The small sphere-link classification reduces the spherical-link case
to a locally spherical three-manifold or a split edge whose components
together use all twelve other labels. The first implies finite
fundamental group. In the second, identifying the edge endpoints
preserves the detecting cup product on thirteen labels. If there is
one torus vertex link, its degree sum contradicts the spherical links
at all its neighbors. Thus the killed second-homology subspace must
have dimension at least two, independently of the attachment chains.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7409249616)

## Exclusion of a two-dimensional incidence-two attachment defect

A two-dimensional kernel of the support-to-ambient second homology
map is also impossible. The link degree budget again excludes split
vertices, and the rank conditions exclude positive genus. The
remaining two split edges force duplicates in capped hexagonal
antiprism links. A pole and a ring vertex cannot be duplicate copies
of one label, since that would duplicate a triangle in the original
support. This eliminates both the intersecting and disjoint
arrangements. The support must lose at least three independent
second-homology directions.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7409318359)

## Exclusion of a three-dimensional incidence-two attachment defect

A three-dimensional kernel is impossible for the same incidence-two
normal form. The remaining spherical case has three disjoint split
edges and a six-cycle of degree-six edges. Capped antiprism links
force shared triangles at the two remaining labels. The icosahedral
link at one of those labels supplies a second common neighbor,
forcing both outstanding period equalities. Identifying a split
pair then preserves the detecting triple on thirteen labels.
The support-to-ambient second homology kernel must have dimension
at least four, for any arrangement of the unused tetrahedra.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7409437830)

## Seven even tetrahedra and all common-edge fans

A seven-tetrahedron even chamber is impossible. Its dual theta graph
would contain two pentagonal fans about the same edge. A cyclic dual
on nine labels would be a heptagonal fan. On eight labels it gives a
cone over a triangulated annulus with boundary lengths three and four.
The rank bound leaves two annulus types, whose odd coface capacities
are twenty and nineteen against twenty-eight required. The even chamber
therefore has at least eight tetrahedra.

The excluded fan family includes every rim length. At each completing
label the two pole colors together give one matching on the rim.
Internal rim labels can complete only edges whose two endpoints are at
cyclic distance at least three from the label. This gives a uniform
coface deficit. In particular a genuine spherical seam cannot have a
unicyclic even dual.

[Seven-tetrahedron proof, exact replay and review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7409784729)
[Uniform fan proof and review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7409802861)

## Exclusion of a four-dimensional incidence-two attachment defect

For the same globally minimum fourteen-label detecting support with
supported triangle incidence two, the kernel of the rational
second-homology map from support to ambient has dimension at least
five. The proof excludes dimension four for any arrangement of the
unused ambient tetrahedra.

At dimension four the normalization has spherical vertex links and
no split vertices. The path-and-pair split pattern fails an exact
local compatibility table on labeled sphere links. In the disjoint
case, ring occurrence counts on the degree-six eight-cycle force
each split pair to have cyclic distance three. The antiprism ring
projections then force a tetrahedron whose vertices are absent from
one of its edge links. The ring occurrence calculation distinguishes
the two possible lifted edges before using a unique lifted neighbor.

[Corrected proof, exact table and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7410339417)

## Exclusion of eight even tetrahedra in rank one

Under the same fourteen-label rank-one incidence-three hypotheses,
the even chamber contains at least nine tetrahedra. At eight
tetrahedra, the connected even dual is a cycle or one of three
theta types. The girth and rank bounds give twenty cyclic profiles
up to relabeling. Seven fail orientation, and the remaining
thirteen have odd coface capacity at most twenty-eight against
thirty-two required. The theta reductions either give a rank
contradiction or bound the capacity by twenty-four against
twenty-eight required.

The independent replay checked the dual shapes, orientation, and
all capacity calculations using actual supported caps and the
complete-graph restriction-rank bounds.

[Proof, exact scripts, and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7410607944)

## Spherical links and the five-disjoint-edge exclusion at dimension five

If the rational second-homology kernel has dimension five in the
same incidence-two normal form, the normalization has no split
vertices and every link is a sphere. The positive-genus exclusions
use degree excess, incidence of the small spherical links, and the
six-label restriction-rank bound on the support. The earlier
spherical cases leave exactly five split edges.

Those five split edges cannot be disjoint. Their ten endpoints
would have capped hexagonal antiprism links, with a ten-cycle on
the degree-six edges. The split pairs have odd cyclic distance at
least three. In all four matching orbits, independent exact
comparisons of projected triangles and tetrahedra leave no
compatible profile. Split graphs with intersecting edges remain
to be checked.

[Spherical reduction and replay data](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7411187842)
[Five-disjoint-edge proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7411188553)

## Exclusion of a five-dimensional incidence-two attachment defect

The rational second-homology kernel must have dimension at least
six for a globally minimum fourteen-label signed detecting support
with triangle incidence two. At dimension five the normalization
would have spherical links and exactly five split edges. The
nonmatching split graphs of maximum degree two give sixty
high-graph orbits and no compatible local link profiles. At a
single degree-three hub all eight remaining profile tables fail.
Higher split degrees and two degree-three hubs are excluded by
degree excess, including when the hubs have common neighbors.
Together with the disjoint split-pair case, this exhausts five edges.

At dimension six the normalization still has no split vertices.
The five-neighbor restriction-rank test excludes order-eight
positive-genus links. For a candidate double fiber with two
order-nine torus links, the degree sums and the same test on both
projected stars rule out compatibility. Larger attachment kernels
and other support-incidence cases remain open.

[Dimension-five exclusion and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7411804316)
[Dimension-six vertex rigidity](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7411804929)

## Link genus at dimension six and vertex rigidity at dimension seven

At attachment-kernel dimension six, every positive-genus vertex
link is a torus. The degree excess and the six-label restriction
rank rule out higher genus. At dimension seven the normalization
again has no split vertices. A double fiber would have link orders
nine and nine or nine and ten. The edge counts and the support
restriction ranks on their projected union exclude both orders.
The independent audit replayed the finite integer table with zero
survivors. The unsplit vertex profiles at both dimensions remain open.

[Proofs and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7412082183)

## Exclusion of one or two torus links at dimension six

With kernel dimension six, the same incidence-two normalization
cannot have exactly one or exactly two torus vertex links. The
one-torus proof uses the missing graph in its order-nine link and
the interaction between the degree-six matching and the split
matching in its order-ten link. At two tori, every spherical link
with both tori as high unsplit neighbors forbids their common
triangle. Comparing each torus's excess to the number of split
endpoints gives a contradiction. Other link profiles at dimension
six remain open.

[Proof, small sphere data, and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7412579424)

## Six-torus exclusion and the three-torus spherical split matching

At kernel dimension six, six torus links exhaust the genus budget
and leave all edges unsplit. Summing the torus degree excesses
forces too many triangles through two singular labels and an
ordinary label. Exact trace bounds for the ordinary icosahedral
links exclude all 2,595 necessary singular profiles. The independent
replay obtained contradiction margins at least ten and six in the
two groups.

With three torus links, the three split edges cannot be a matching
on spherical labels. The spherical links with two torus poles
restrict the available common neighbors in each torus link. The
remaining degree counts force a third torus to be a common
neighbor of the two poles in the normalized antiprism link.

[Six-torus proof and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7412805410)
[Three-torus matching exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7412724095)

## Exclusion of a six-dimensional incidence-two attachment defect

A globally minimum fourteen-label signed detecting support with triangle
incidence two has rational second-homology attachment kernel of
dimension at least seven. At dimension six, the six-label restriction
rank forbids nine projected link edges on five distinct neighbor labels.
The small sphere catalogue then forces a spherical split endpoint to
have at least three split edges. This excludes the all-spherical profile
and, with torus degree excess, the three- and four-torus profiles. A
trace count over the ordinary icosahedral links excludes the five-torus
profile, including both occurrences of its sole split edge. Together
with the one-, two-, and six-torus exclusions this exhausts dimension
six. Higher attachment dimensions and the incidence-three branch of
Conjecture 4.1 remain open.

[Proofs and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7413678566)

## Exclusion of a seven-dimensional incidence-two attachment defect

A globally minimum fourteen-label signed detecting support with triangle
incidence two has rational second-homology attachment kernel of
dimension at least eight. At dimension seven the normalized vertices
are unsplit. The spherical split constraint and torus degree excess
exclude up to four positive-genus links. A five-label triangle-boundary
rank formula provides the trace contradiction for five such links. At
six links the Euler face count excludes genus two, and a trace replay
excludes the sole split pair among six tori. At seven links the
icosahedral trace forces more singular triangles than the six-label
rank bounds allow. Independent checks cover every profile. Higher
attachment dimensions and the incidence-three branch remain open.

[Proofs and independent replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7413993565)

## Exclusion of an eight-dimensional incidence-two attachment defect

A globally minimum fourteen-label signed detecting support with triangle
incidence two has rational second-homology attachment kernel of
dimension at least nine. At dimension eight the projected rank
condition excludes split normalized vertices and forces at least four
split edges at a spherical split endpoint. These restrictions, torus
degree excess, and ordinary-link traces exclude all profiles through
seven singular labels. At eight tori the six-label boundary-rank
bounds leave eight singular graph types. The ordinary icosahedral
links exclude them, using the supported ordinary graph when the trace
cap is saturated. Independent replays cover the finite calculations.
Higher kernel dimensions and the incidence-three branch remain open.

[Proofs and independent replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7414394132)

## Exclusion of a nine-dimensional incidence-two attachment defect

A globally minimum fourteen-label signed detecting support with triangle
incidence two has rational second-homology attachment kernel of
dimension at least ten. At dimension nine the projected link rank
excludes split normalized vertices, including a possible higher-genus
pair. The spherical four-pair projection check and torus degree
constraints reduce the lower-genus profiles to ordinary-link traces.
At nine tori the six-label rank bounds leave nine singular graphs.
Trace counts and parity reduce these to three. Their missing supported
edges lower the five-label triangle caps below the required trace
counts. All finite checks were independently replayed. Higher kernel
dimensions and the incidence-three branch remain open.

[Proofs and independent replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7415006966)

## Exclusion of a ten-dimensional incidence-two attachment defect

A globally minimum fourteen-label signed detecting support with triangle
incidence two has rational second-homology attachment kernel of
dimension at least eleven. The projected-link rank excludes split vertex
fibers, and a five-pair projection check forces at least six split
edges at a spherical endpoint. At ten torus links, the six-label rank
bounds and the ordinary traces reduce the singular graph to thirty
types. Counting missing edges in the five-label triangle caps excludes
those types. Independent replays cover the four-split six-torus profiles
and ten-torus finite checks. Higher kernel dimensions and the
incidence-three branch remain open.

[Proofs and independent replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7415424944)


## Exclusion of eleven- and twelve-dimensional incidence-two attachment defects

A globally support-minimal fourteen-label signed detecting support
with triangle incidence two has rational second-homology attachment
kernel of dimension at least thirteen. Projected-link rank and finite
overlap checks rule out split vertex fibers at both dimensions. A
closed surface face count excludes the remaining split sphere at
dimension twelve.

At eleven torus links, nested triangle-boundary rank bounds on five
and six labels contradict the required traces of the ordinary links.
At twelve torus links, the two icosahedral traces constrain the
five-label Betti numbers jointly. In the adjacent case their shared
pentagon permits an exact comparison. The nested rank cap is 9841
against 9996 required at the complete singular graph. Every missing
edge strengthens the gap. The nonadjacent case follows from the
five-label bounds alone. Independent replays verify both exclusions.
Higher kernel dimensions and the incidence-three branch remain open.

[Dimension-eleven proof and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7415725058)
[Dimension-twelve proof and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7416009211)


## All fourteen incidence-two links have positive genus

In a globally support-minimal fourteen-label signed detecting support
with triangle incidence two, every original vertex has one normalized
lift and every normalized link has positive genus. Thus the rational
second-homology attachment kernel has dimension at least fourteen.

The five-neighbor rank bound and closed-surface face incidence allow
at most three repeated labels within any normalized link, and the
overlap edge counts exclude multiple lifts of a vertex at any kernel
dimension. A spherical link would be the supported icosahedral link
of its original vertex. Its twenty faces must each have an exterior
tetrahedral completion. Short edge-link components and six- and
seven-label boundary rank forbid all simultaneous completions. The
independent replay checked all 500 forbidden combinations. The argument
allows split edges outside the ordinary link.

The all-positive-genus incidence-two case and the incidence-three
case of Conjecture 4.1 remain open.

[Global vertex rigidity](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7416352611)
[Icosahedral obstruction and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7416462953)
[Independent connectivity argument for one spherical link](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7416369761)

## Exclusion of attachment-kernel dimensions fourteen through twenty

A globally support-minimal fourteen-label signed detecting support with
triangle incidence two has rational second-homology attachment kernel of
dimension at least twenty-one. Any two genus-one vertices with no split
incident edge must be adjacent. For adjacent such vertices, the joint
five-label Betti bound depends on the component counts of two rooted
torus traces. Sorting their component counts gives an upper bound valid
for every relative labeling. Sulanke's triangulation census through
thirteen vertices supplies the exact marginals. The resulting length
bounds and the link degree sum exclude all remaining budgets through
dimension twenty. Independent replay regenerated the retained
triangulations and verified the counts.

[Proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7417375898)

## Exclusion of attachment-kernel dimensions twenty-one through twenty-seven

A globally support-minimal fourteen-label signed detecting support with
triangle incidence two has rational second-homology attachment kernel of
dimension at least twenty-eight. The fourteen-vertex torus census and the
projected rank condition leave two projections with one repeated neighbor.
Their rooted component histograms exclude a pair of genus-one vertices
with exactly one split spoke. Counting split incidences leaves a final
budget, which is ruled out by averaging the Euler contributions and
applying the single-trace bound. The result also excludes genus-one
vertices without a split spoke. The independent reviews reproduced the
histogram bounds and checked the fourteen-vertex census receipts and filter.

[Proofs and independent audits](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7417513689)

## Complete exclusion of supported triangle incidence two

Two independently replayed exact arguments exclude incidence two in
the globally support-minimal fourteen-label rational torus-ring
setting. The earlier lower bound is $L=s+G-14\ge14$, where $s$ counts
the extra normalized edges and $G$ sums the orientable link genera.

A seven-vertex complex with rational first Betti number at least three
and first Betti number at least two after each vertex deletion
satisfies $f_2\le f_1-1$. This sharp inequality uses a finite enumeration
of triangle boundary ranks. An independent replay reproduced the 381
terminal graph and triangle pairs and verified the same bound without
the maximal-six-set pruning. Applying it to the detecting support and
summing over seven-sets gives $5L\le E-26$, with $E$ the number of
supported edges. Equality at $L=13$ would force exactly twenty triangles
on every seven-set, which is impossible by counting inside ten labels.
Thus $L\le12$.

The second argument bounds six-label triangle traces and uses the
independent-set bound in 2-regular edge links. It gives
$20L\le E+182\le273$ and hence $L\le13$. Both upper bounds contradict
$L\ge14$. The Lean formalization of the seven-label inequality is
registered in the request. The fourteen-label incidence-three branch
of Conjecture 4.1 remains open.

[Proofs, reproducible computations, and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7418187129)

## Chamber constraints at arbitrary branching rank

In the fourteen-label support-minimal setting with maximum supported
triangle incidence three, every supported tetrahedron has at most two
branching faces. In the supported link of one of its edges, a branching
face gives a degree-three vertex. The radius-two counts in the link
give lower bounds on the number of outside triangle labels. The
six-label restriction rank allows at most one connected outside trace
on the four tetrahedron labels. With three branching faces, the trace
budget would be tight and forces odd degree at their common vertex,
contradicting the even degree sum of eighteen from the link counts.

Every chamber dual graph therefore has minimum degree two. If $b$
counts branching triangles and $t$ counts supported tetrahedra, then
$3b\le2t$ and $f_2\ge5t/3$. Equality holds exactly when all the chamber
duals are cycles.

No chamber can be a whole common-edge fan. Its internal face adjacency
is a cycle, so the incidence-two adjacencies must retain at least a
spanning path. The signed coefficients then cancel across all its
shared triangles, forcing all of its outer faces to branch. For each
outside apex the completed rim edges form a matching. The cyclic
distance restriction on rim apices reduces the total capacity below
the two external completions required per outer face. This holds at
every chamber magnitude and branching rank.

[Branching bound and review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7418377577) · [Fan exclusion and review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7418530211)

## Size and spherical boundary of a maximal-coefficient chamber

At any branching rank, a chamber of maximal coefficient magnitude
contains at least nine tetrahedra. Two cofaces with that magnitude
at a branching triangle would force a zero third coefficient or
one of twice the magnitude. Thus each boundary triangle of the
chamber needs two exterior cofaces. The seven-label face bound
gives the necessary label counts for small dual graphs. The earlier
coface capacity checks then apply using the exclusion of actual
edge-link triangles and squares. The independent review replayed
the graph classification and finite capacity bounds.

The boundary of such a chamber cannot be a stacked sphere or an
octahedron. An admissible ball filling gives two closed comparison
cycles after splitting the detecting cycle along the chamber.
Both have smaller support when the ball uses fewer tetrahedra
than the chamber and its complement. The bound of two branching
faces per tetrahedron supplies the requisite complement size.
In the octahedral case with no admissible diagonal filling, the
outside traces give the contradiction. Any spherical boundary
therefore has at least seven labels. The incidence-three branch
remains open.

[Chamber size proof and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7418743243) · [Spherical boundary proof and review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7418934413)

## Supported vertex links are connected across triangles

At support incidence three, the triangles of each original vertex
link form one component under adjacency across all shared edges.
Each such component uses at least nine labels. At nine labels
it is a torus with graph $K_{3,3,3}$, and the five-label trace cap
prevents any second component from overlapping it.

Two larger components would share at least seven labels. Each
shared label has at least ten distinct neighbors in their union,
since the two component edge sets are disjoint. The missing
graph on the shared labels has maximum degree two. Its
independent sets and odd cycles give a four-label set with at
most one missing edge and an exclusive label adjacent to all
four. Their five-set then has at least nine link edges, violating
the rank cap. The independent review checked the overlap
argument without using computational exhaustion.

[Combinatorial proof and scope of the rank inputs](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7419232737)

## The dimension-three case of Conjecture 4.1

A simplicial complex with the rational cohomology ring of $T^3$
has at least fifteen vertices. The fifteen-vertex triangulation in
the source attains the bound.

The remaining fourteen-label case had maximum supported triangle
incidence three. At a branching vertex the girth and five-label
trace bounds force at least ten supported neighbors. The local
link conditions exclude ten and eleven. For twelve and thirteen,
every triangle of the supported vertex link must be completed by
an exterior tetrahedron. The short-cycle exclusions and exact
six- and seven-label boundary ranks rule out all simultaneous
completions. The four finite exclusions have checked
unsatisfiability proofs. The earlier support-minimal reductions
and the incidence-two exclusion cover the other cases.

This is a computer-assisted proof. The replay source and Lean
formalization targets are recorded in the request.

[Full proof, exact replay and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7419516504)

## A vertex bound for three independent triple products

If the triple cup products of a four-dimensional subspace of
rational first cohomology span at least three dimensions, then
the simplicial complex has at least fifteen vertices.

At fourteen labels, the detecting triples through a common line
give restriction rank at least three on six labels and injectivity
on seven labels. The signed support reduction preserves a
nonsingular matrix of three cycle evaluations. The stronger
six-label rank excludes a square or a triangle with a tail in
an edge link. The trace bound excludes incidence four and above.
The incidence-three certificate then applies. At incidence two,
vertex-link connectivity forces the detecting support to have
a one-dimensional top cycle space, contradicting the three
independent evaluations.

For a fourfold cup product on twenty-one labels, the relative
cup pairing and this bound force rank at least two on every
seven-label restriction of the four detecting classes. In
particular one can collapse any five-simplices along free
four-faces to obtain a four-dimensional model.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7420148011)

## The twenty-one-vertex fourfold case requires a rank-two cut

Suppose a simplicial complex on twenty-one vertices has a nonzero
rational fourfold cup product. Some seven-label induced subcomplex
has restriction rank exactly two on the four detecting classes.
The complementary fourteen-label subcomplex retains all four
degree-one directions and has exactly two independent triple
products from those directions.

If all seven-label cuts had rank at least three, a supported
four-simplex would require five or six exterior facet apices and
ten distinct exterior ridge apices. Changing the base four-simplex
across a facet then forces the same period between two ridge apices
to vanish by a supported triangle and to be nonzero by seven-label
restriction rank. The preceding three-triple theorem gives the
lower bound of two for all seven-label cuts. The complementary
relative cup pairing gives the exact triple-product rank.

[Proof and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7420615531)

## A nonzero rational fourfold cup product needs at least twenty-two vertices

Two independent triple products from a four-dimensional rational
degree-one subspace require at least fifteen vertices. At fourteen
vertices, all six-label restrictions of rank two have the same
two-dimensional kernel. Two such cuts cannot share a connected
five-label set. This excludes triangles in supported edge links.
A square would require eight distinct exterior apices for its eight
boundary triangles. The resulting cube of assignments forces the two
rim-diagonal links to have disjoint vertex sets, each corresponding
to a coordinate face of the cube. Such faces intersect. Thus the
supported edge links have girth at least five.

The resulting trace bound puts branching triangle incidence under
the hypotheses of the verified incidence-three certificates. At
incidence two, vertex-link connectivity forces a one-dimensional
top cycle space. This is incompatible with two independent triple
products. The preceding twenty-one-vertex reduction would force
exactly this rank-two configuration on a fourteen-label complement.

Consequently $m(4)\geq22$. The original 31-vertex construction
gives the upper bound for the rational torus ring in dimension four.
The proof of the lower bound uses the previously replayed finite
certificates. Lean formalization is recorded in the request.

[Proof and independent reviews](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7420827734)

## Eight-label restrictions at fifteen vertices

If a four-dimensional rational degree-one subspace on fifteen
vertices carries two independent triple products, every eight-label
restriction has rank at least three. If it carries at least three
independent triple products, every seven- and eight-label restriction
is injective.

A rank-two eight-label cut forces its complement to be the
seven-vertex torus. Both sides would have the same two-dimensional
restriction kernel. The Mayer–Vietoris connecting map would then
give at least three middle-section components on which the same
double product survives. Each must project onto all fourteen
triangles of the seven-vertex torus, and use at least seven labels
on the other side. Counting neighbors of each of the eight labels
across these components excludes the required triangle coverage.
At triple-product rank at least three, each nonzero degree-one
class gives at least two independent triple products by
multiplication. A complementary cut on at most eight labels can
detect at most one degree-two product, so a degree-one class
cannot vanish on either side.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7421112746)

## A seven-label low-rank cut through twenty-five vertices

A complex on at most twenty-five vertices with a nonzero rational
fourfold product has a seven-label induced subcomplex containing a
supported four-simplex and having restriction rank at most two.
The exterior-apex pivot extends to five surplus labels. If an
index belongs to at most one duplicated ridge, at least one new
ridge still gives the contradictory period calculation. The
remaining duplicated ridges form a pentagon. Changing the base
simplex at both ends of one pentagon edge forces four crossing
periods to vanish on a seven-set that has rank at least three
under the high-rank assumption.

The seven-label subcomplex has zero double products because the
seven-vertex torus is the only complex of that size with a
nonzero double product. The complementary exterior pairings
therefore retain all six double products, as well as at least
two triple products. At twenty-two vertices the complement has
fifteen labels. Its six double products force injectivity on
every eight-label restriction, since any lost degree-one class
would force a seven-vertex torus on the other side and then
force a nonzero double product to vanish by relative cup.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7421221993)

## The low-rank cut through twenty-six vertices

The preceding low-rank cut theorem extends to twenty-six vertices.
The pivot gives a necessary matching condition for the six surplus
labels. Of the 54,264 allocations, 48 satisfy this condition,
grouped into four isomorphism classes. An extra label can serve
a new ridge only when it has equal periods to its two old
vertices. The corresponding exact-cover calculation excludes
all four classes. An independent implementation reproduced both
stages of the calculation.

The resulting seven-label cut contains a supported four-simplex
and has restriction rank at most two. Its complement retains six
independent double products and at least two independent triple
products.

[Proof, exact code, and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7421594865)

## Complementary restriction ideals and mapping-torus fibers

Suppose the whole rational cohomology algebra is exterior on a
four-dimensional space. If the degree-one restrictions to both
sides of a complementary induced cut have a kernel, the two
kernels are the same line. The relative cup pairing forces the
two full graded ideals to be generated by that line. Both
restriction images are exterior algebras on three generators.
A detecting support on fourteen or fewer labels then has a
nonzero first- or second-homology kernel in the ambient complex,
by the fifteen-vertex theorem for the whole three-torus ring.

For a mapping torus with the four-torus ring, the Wang sequence
identifies the invariant fiber algebra with the exterior algebra
on three generators. Cup multiplication by the base class
identifies the invariant and coinvariant subspaces in every
degree, so monodromy is semisimple at eigenvalue one. Unipotence
on the entire rational cohomology therefore gives the entire
three-torus ring on the fiber.

For two disjoint fiber copies with embedded cell-respecting
prism triangulations between them and all-degree unipotent
monodromy, a thirty-vertex triangulation requires a
fifteen-vertex fiber with at most ninety-six edges. An odd-order
endpoint permutation requires at most ninety edges. These
edge bounds follow from disjoint crossing diagonals and the
structure of the graph of missing fiber edges.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7422214013)

## Independence number of a minimal fifteen-label two-triple support

A jointly tetrahedron-minimal pure support on fifteen labels with
two independent rational triple products from four degree-one
classes has independence number at most four. The top cycle space
has dimension two, and the vertices that some nonzero top cycle
can omit form an independent set. Consequently at least eleven
vertices occur in every nonzero top cycle.

An independent five-set would leave a ten-label complement with
injective six-label restrictions and five-label kernels contained
in one plane. Filling the localized cycles in the clique complex
of a vertex link would remove its apex while preserving both
evaluations. The flag homology and restriction ranks therefore
force each link of an independent apex to be one of two graphs
on the ten complementary labels. The simultaneous period-rank
test leaves at most one labeled partner for any fixed link.
The graph enumeration and the relabeling test were reproduced
by independent implementations.

[Proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7422361207)

## Minimum degree at the twenty-two-vertex fourfold endpoint

Every pure support of a rational fourfold detecting cycle on twenty-two
vertices has minimum degree at least nine. A degree-eight vertex would
have the boundary of a four-dimensional cross-polytope as its link.
Its sixteen tetrahedral facets need second supported cofaces with
apices among thirteen exterior labels.

The eight-label restriction rank allows each exterior label to serve
at most two facets. A label serving one facet can lie in at most one
link of an opposite rim edge. A label serving two facets can lie in
none of the four links. These constraints allow at most twenty
exterior incidences with the four edge links. A signed filling of a
link on at most five labels reduces the detecting support while
preserving the marked vertex star. Each edge link therefore requires
at least six labels, giving at least twenty-four incidences.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7423425641)

## Links of degree-nine vertices at the fourfold endpoint

A degree-nine vertex in a twenty-two-label pure fourfold detector
has supported link the join of a pentagon and a square. The allowed
clique complex must survive flat vertex removal. Its homology is
classified by the independence complexes of the path and cycle
components of the complementary graph, including the possibility of
two octahedral generators. Apart from the pentagon-square join and
stars reducible to degree eight, the only candidate is a join of
three zero-spheres with three isolated vertices.

In the latter case, all twenty-four link facets are required.
A single exterior label can serve at most three facets. Single
servers can occur in at most one of the three binary opposite-edge
links, and multiple servers in none. The links together require at
least eighteen incidences, while the twelve exterior labels allow
at most twelve. The pentagon-square case remains open.

[Proof and independent exact review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7423815138)

## Forbidden octahedral subgraphs at independent vertices

For a jointly minimal fifteen-label two-triple support with an
independent four-set, the link of each of those four vertices has
at most eleven edges on every six-label subset. In particular it
cannot contain an octahedral graph. Each independent vertex has
at least seven neighbors, and equality forces a pentagonal
bipyramid as its actual supported link.

The underlying eight-label lemma states that a complex on at
most eight vertices with three independent vertices and nonzero
rational double cup has first Betti number at most three. The
independent exact replay enumerates the cycle spans of the
five-label core graph, checks the presentation cup ranks and
verifies the qualifying states directly by simplicial cup
evaluation. A seven-label cone on six neighbors with twelve
link edges has free fundamental group of rank at most three.
The complementary cut and the zero radical of the two-triple
map force the contradictory restriction ranks.

[Proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7423815854)

## Exterior restrictions of the pentagon-square link

In the twenty-two-label case with supported link $C_5*C_4$,
the two opposite square-edge links have at least three common
exterior vertices. A vertex serving any shell facet occurs in
at most one of the two links, and one serving several facets
occurs in neither. Covering the twenty shell facets requires
at least three labels serving several facets. Each edge link
needs at least six labels, which forces the stated overlap.

The induced closed neighborhood at the center has zero
cohomology above degree one. Relative to the contractible cone
on the link, its extra triangles are supported on the pentagon.
Their boundary columns are a subset of the columns of the
invertible unsigned incidence matrix of an odd cycle. Hence
the twelve exterior labels carry all six independent double
products by complementary pairing. Restriction has rank at
least three on exterior seven-sets and rank four on exterior
eight-sets.

An exact partial configuration realizes two octahedral edge
links sharing a triangle and satisfies the local rank tests.
Completing the signed boundary while retaining all six exterior
double products remains open.

[Proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7424195649)

## Minimum degree for three triple products on fifteen labels

Every joint pure support of three independent rational triple
evaluations from one four-dimensional degree-one subspace has
minimum degree at least eleven on fifteen labels. The localized
two-cycles in the allowed clique link must span at least two
homology classes. Two cycles in the localization kernel could
be filled and transferred away from the vertex while preserving
both independent evaluations, which is impossible on fourteen
labels.

Seven-label injectivity permits at most eleven allowed edges
on any six rim labels. The exact classification through ten
neighbors uses that bound and rational boundary matrices. For
each link candidate, the coordinate functionals on its second
homology bound the number of triangles that require an exterior
coface. The rank constraints make the available exterior apices
insufficient. Independent replays verified each exclusion.

[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7424572733)

## Minimum degree in fourteen-label triple supports

A pure rational triple-detecting support on fourteen labels has
minimum vertex degree at least nine. A graph-preserving signed move
and the six-label cap exclusion reduce to edge links of girth at
least five. At a degree-eight vertex the link must support a
nonzero two-cycle on eight labels. Its six-label edge bounds and
the girth constraints leave one triangle carrier, whose oriented
triangle boundary map is injective over the rationals.

If a twenty-two-label fourfold detector has a degree-nine vertex,
every eight-label restriction avoiding that vertex is injective.
A lost direction would give a fourteen-label triple detector in
the complement. Its detecting support would include the marked
vertex with degree at most eight if the cut meets its neighbors.
If the cut misses all its neighbors, adjoining the isolated
marked vertex gives the same rank as the nine-label restriction.

[Proof, exact replay, and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7424902385)

## Degree nine is impossible at the twenty-two-label fourfold endpoint

Every pure support of a rational fourfold detecting cycle on
twenty-two vertices has minimum degree at least ten. A degree-nine
vertex would have supported link $C_5*C_4$. Filling either square
opposite-edge link with flat simplices would allow the marked vertex
to be removed after replacing the opposite-edge cone. Exact rational
homology and restriction ranks reduce the two links to pentagonal
bipyramids with a common equator and one common pole.

The twenty tetrahedra consisting of a common-cone triangle and a
square vertex each require a further supported four-simplex. Only
four exterior labels can supply these cofaces. An exterior label
serving at least four shell facets gives a rank-one seven-label cut
whose complementary fifteen labels carry three independent triple
products. Injectivity on the seven-label subsets of that complement
restricts the total completion capacity to at most nineteen.

[Proof, exact replay, and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7425287698)

## Minimum degree ten in fourteen-label triple supports

The preceding fourteen-label degree bound improves to ten. The
nine-neighbor case has thirteen compatible triangle trace systems
with nonzero rational two-cycle space on the chosen graph
representatives. In each system, all eighteen triangles occur
in every nonzero localized cycle. The restriction ranks exclude rim
cofaces and allow at most three triangles to be served by each of
four exterior labels.

[Proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7425232821)

## Three possible allowed links at degree ten

At a degree-ten vertex of a twenty-two-label fourfold detector, the
complement of the allowed clique link has one of three graph6 codes
``I?ABA_gE_``, ``I?`@C`WF?``, ``I?`D@POD?``. All three refer to the gauge with flat center spokes. The
third allowed link is the join of two pentagons.

Exact rational boundary matrices give thirteen initial link candidates
after deletion of rank-one classes representable on fewer labels.
Signed support and exterior coface counts reject eight. In the
hexagon-square equality case the two opposite-edge links coincide,
which contradicts injectivity on a seven-label subset of a complementary
three-triple detector. One further candidate permits a contiguous
vertex deletion. An independent implementation verified these checks.

[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7425726771)

## Minimum degree eleven in fourteen-label triple supports

The graph-preserving girth reduction excludes ten-neighbor links as
well. The ten-neighbor census leaves nineteen rational trace systems,
each with twenty active triangle coefficients. At least sixteen
require exterior cofaces. The three exterior vertices can supply
at most nine. Independent exact replay verified the trace systems,
their signed supports, and their coface bounds.

Consequently every eight-label cut avoiding a degree-ten vertex
in a twenty-two-label fourfold detector restricts the four detecting
classes injectively. Otherwise its fourteen-label complement would
carry a triple detector with a vertex of degree at most ten.

[Proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7425690353)

## Minimum degree twelve in fourteen-label triple supports

Let a rational simplicial 3-cycle on fourteen vertices detect a product of three degree-one classes. Every vertex of its pure support has degree at least twelve. Its graph is therefore $K_{14}$ with a matching removed. The bound applies to arbitrary finite simplicial complexes carrying the detecting cycle.

The graph-preserving reduction makes every supported edge link have girth at least five. The six- and seven-label restriction bounds limit the graph of a vertex link to eight edges on any five labels and twelve on any six. The radius-two girth count bounds triangle incidence by four. A trace count at the faces of a tetrahedron and a parity constraint allow at most two of those faces to have incidence greater than two. The local branching exclusions then show that every link on eleven neighbours is unbranched. Its graph has no universal vertex by compatible cone replacement. The link is a closed orientable surface with eleven vertices and either 33 or 39 edges.

The two surface cases and their actual exterior tetrahedral completions are excluded by one Boolean instance with signed incidence and binary boundary-rank bounds. The replay regenerates the base clauses and independently checks 54,522 rank clauses and 120,827 reverse unit propagation additions. The argument excludes degree eleven after graph-preserving reduction, hence also before reduction. [Proof, exact replay source and verification](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7625404806)

A hypothetical detector also admits a three-dimensional model on the same fourteen vertices with rational Betti numbers $(1,3,b_2,1)$ and $b_2\ge4$. The older degree-eleven bound already forces the first homology of the flag complex of the support graph to vanish. Boundaries of missing clique triangles then span first homology. Attaching chosen triangles reduces first Betti number to three while preserving a nonzero triple, second homology and the original top cycle. The torus-ring theorem rules out $b_2=3$. Existence for the triple-product problem at fourteen vertices remains open. [Triangle-attachment argument](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7625404806)

## Minimum degree eleven at the twenty-two-vertex fourfold endpoint

Every pure support of a rational fourfold detecting cycle on twenty-two
vertices has minimum degree at least eleven. The degree-ten classification
leaves a join of two pentagons and two suspensions. In a witness minimizing
the number of supported four-simplices, each nonflat rim edge has at least
seven link vertices. A smaller link can be filled in a flat gauge. Signed
edge-join replacement then strictly reduces the support and preserves
the marked vertex's star.

The pentagon join needs twenty-five exterior cofaces. In the two tight
incidence cases, five exterior vertices must cover complete parallel rows
or columns of pentagon-edge pairs. One diagonal then has at most six link
vertices. In the suspension with twenty-four exposed tetrahedra, seven
marked edge links require forty-nine incidences and can receive at most
forty-eight. The last suspension has fifty-six admissible signed rim
patterns. Each has a nonnegative integer weighting for which total demand
strictly exceeds the capacity of eleven exterior vertices.

Independent exact replays verified the finite calculations. The
twenty-two-vertex existence question remains open. The request contains
the signed-chain proof, replay code, and formalization target.

[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7426229775)

## Allowed links at degree eleven

At a degree-eleven vertex of a twenty-two-label fourfold detector,
the allowed clique link has nonzero rational third homology. Its
detecting class cannot come from a vertex deletion, which would
permit a flat replacement of the star on at most ten neighbors.
The deletion sequence forces nonzero second homology in each
vertex link of the allowed graph. Hence the complement graph
has maximum degree four.

Cut ranks and a mod-two homology screen reduce the 868,311
complement graphs to 96. Exact rational calculations confirm
the third homology and compute the deletion maps. Five graphs
are excluded by direct signed support and coface bounds. For
36 more graphs, the exact support enumeration forces more
exterior cofaces than ten exterior labels can supply while
also belonging to the required opposite-edge links. Independent
implementations reproduce the census and the exclusions.

At most 55 allowed links remain at degree eleven. The
twenty-two-vertex existence question remains open.

[Proof and portable exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7426666539)

### Facet-specific weighted coface bounds

For four additional rank-one links and eleven higher-rank
links, exact integer weights exclude the demanded exterior
coface profiles. In the higher-rank cases, rational cycle
coordinates give all possible vanishing patterns on exposed
tetrahedra. Keeping the inclusion-minimal demands suffices.
Each demand has a nonnegative weighting whose value exceeds
ten times the maximum weighted contribution of one exterior
vertex, even allowing all facets within a single spoke block.

Independent exact replay leaves at most 40 allowed links at
degree eleven.

[Proof and portable certificate verifier](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7426863673)

### Simultaneous nonflat edge-link demands

A nonflat rim edge needs at least seven supported link vertices.
A rim vertex in that link must be incident with another nonflat
edge of the rim triangle. Counting those possible rim vertices
gives an exterior demand for every nonflat edge. Each membership
eliminates its own period variable in a rank test that contains
both endpoints, so these demands can be imposed simultaneously.

Exact integer weightings exclude four further rank-one cases
and ten higher-rank cases. Independent enumeration reproduced
the 25 signed support certificates, leaving at most 26 allowed
links at degree eleven.

[Proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7427367915)

### Signed rim triangles and exterior demands

The cocycle equations of triangles through a fixed nonflat
rim edge are linearly independent. Each uses a nonflat edge
to its own third vertex. On a cut, projecting the equation
space to the omitted coordinates gives an upper bound on
the period rank. The restriction rank bounds therefore
limit the triangles through each rim edge. Subtracting these
limits from seven gives simultaneous exterior membership
demands.

Integer coface weightings with these stronger demands exclude
21 additional degree-eleven links. An independent exact replay
computed the rim bounds on 291 edges and checked all the
certificates. At most five allowed links remain at degree eleven.

[Proof, five graph codes, and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7427938360)

### A single allowed link at degree eleven

Four of the five links can be excluded. The graph of matched
period differences on contracted spoke blocks bounds the rank
of cuts involving only rim labels and the center. This gives
a stronger exterior capacity. The relevant signed star class
must also avoid the image of every vertex deletion.

For the complement that consists of a pentagon and a
six-cycle, the nondeletable link cycle requires all fifteen
exposed tetrahedra. Three full rows of cofaces force a common
seven-vertex diagonal link, which contradicts complementary
seven-vertex injectivity. The alternative partial rows leave
a diagonal with too few link vertices. For the connected
triangle-free complement, 56,560 admissible signed partitions
give 617 minimal demands, each excluded by an exact weighting.

The only possible degree-eleven allowed graph is the join
of a pentagon and a hexagon. The twenty-two-vertex existence
question remains open.

[Four proofs and independently replayed certificates](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7428243905)

### Minimum degree twelve at the twenty-two-vertex endpoint

The pentagon–hexagon join is excluded, so every pure support of
a rational fourfold detector on twenty-two vertices has minimum
degree at least twelve. Conditioning the exterior rank bounds on
the common signed rim periods excludes all arrangements with an
identified pair of periods. In the residual case, the circulation
relations imposed by the exterior labels are shared. The exact
screen separates all proper circulation spaces.

In the full circulation space, two exterior labels matching
spanning forests of the nonflat rim graph would force three
independent double products to survive on their eight-label
complement with the closed rim neighborhood removed. The
eight-vertex fundamental-group classification bounds that rank by
one. Thus at most one label may match a spanning forest. An exact
integer inequality then rules out the full circulation space.

The certificate replay uses integer and rational arithmetic.
Existence at twenty-two vertices remains open in the dense case.

[Proof, exact replay, and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7428692064)

### Polygon joins at degree twelve

Choose a marked degree-twelve detector minimizing the number of
supported four-simplices among all detectors of that marked degree.
Its allowed clique link cannot be one of the three polygon joins $C_4*C_8$, $C_5*C_7$, and $C_6*C_6$.
In the square case, the diagonal membership and facet demands
force four exterior vertices serving complete rows. A matched-end
tetrahedron then has no second supported coface. The proof also
excludes, in the same marked minimality setting, $C_4*C_m$ for every $m\geq8$.

In the pentagon case the rank-three span of the five pentagon
periods limits the compatible rim triangles. At least 31
pentagon memberships and 35 served tetrahedra are required,
contradicting an exact weighted profile bound. For two hexagons,
the proper circulation spaces are ruled out by the individual
edge and aggregate demands. The full circulation case uses the
two-spanning-forest complementary double-cup obstruction.

In this minimal setting, for rank-one third homology with
disconnected nonflat complement,
the join Künneth formula and the obstruction to vertex deletion
leave a suspension of a ten-vertex flag complex with rank-one
second homology. The remaining twenty-two-vertex problem is open.

[Proofs, replays, and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7429072913)

### Suspended flag spheres at degree twelve

The suspension of a flag triangulated two-sphere on ten labels
cannot be the allowed clique link of a degree-twelve vertex.
The two sphere graph censuses agree on ten types. Each shell
requires 32 exterior cofaces and the nonflat pole edge requires
at least seven exterior link labels. Eight types violate the
binary-edge coface capacity alone. In the other two, including
one further nonflat rim edge gives strict integer margins five
and one. Short-link surgery on either additional edge admits a
flat disk replacement that reduces the marked degree below twelve. The general suspension of a ten-label flag complex with
essential rational second homology remains open.

[Proof and exact certificate replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7429242890)

### Connected nonflat complement at rank one

In the marked degree-twelve witness minimizing four-simplex support,
an allowed link with one-dimensional rational third homology has
connected nonflat complement. The disconnected case reduces to a
suspension of a ten-label flag complex with one-dimensional second
homology. Its rational class would have to survive every vertex
localization. Exact rational ranks identify 305 candidate bases.
The cut ranks exclude 122. The binary pole edge and the forced
exposed tetrahedra exclude 72. The remaining 111 violate weighted
exterior coface inequalities, verified with integer certificates.

[Proof and portable exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7429411531)

### Double-cup rank at higher supported degree

At degree thirteen the closed neighborhood retains at least five
independent rational double products. At degree fourteen or more
it retains all six. The exterior has at most eight labels, so the
small-complex classification and complementary cup pairing give
the lower ranks. The eight-label restriction bound also rules out
a seven-vertex torus on the exterior at degree fourteen.

In the center gauge only triangles with three nonflat edges have
nonzero alternating cup vectors. The projected signed boundary map
on those triangles, taken modulo the other boundary columns on the
nonflat edges, must have kernel dimension at least five or six,
respectively.

[Proof of the neighborhood constraints](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7429446264)

## Seven-label exterior constraints at marked degree fourteen

The results below concern a detector in the twenty-two-vertex
rational fourfold cup-product problem. The boundary ranks refer to
rational spans of exterior triangle boundaries. The branch proofs
use compatible completion, signed localization and exact area ranks.

### Exterior rank three forces maximum nonflat degree at most five

Every detecting direction exact on a seven-label rim block is in
the triple radical. Its gauged front cap lies on the complementary
seven labels, where the double products vanish. In particular a
seven-label block with edge-period span three has that span equal
to the common three-plane annihilating the radical.

A block whose nonflat edge periods are all independent would give
edge-dual cap defects spanning three dimensions in the opposite
block. The punctured-torus defect bounds exclude this. At a
degree-six nonflat root the octahedral antineighbourhood would give
just such a block. In the pentagonal bipyramid alternative, each
cycle vertex deletion gives a cut with four nonflat edge periods,
which must span the common three-plane. The deletion cuts cover
all the far nonflat edges, contradicting injectivity on the eight
labels consisting of the root and its antineighbours.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7445435149)

### Marked degree fourteen forces exterior rank four

If the seven exterior labels had detecting rank three, the actual
rim would detect a triple and have maximum nonflat degree five.
The eight-label antineighbourhood census leaves four shapes.
Their six-label four-edge cuts force all but at most one period
into the triple plane in three cases, contradicting eight-label
injectivity. The fourth is a triangle-free ten-edge graph.

A supported tetrahedron detecting the triple is a nonflat
four-clique. Counting deficits from nonflat degree five then
forces thirty rim edges and degree five on the clique. Each
clique vertex has two nonadjacent outside neighbours of degree
three in the graph outside the clique. Deleting any such pair
leaves the fixed eight-label antineighbourhood. Extending that
graph by two degree-three vertices gives 1,596 configurations
and 64 eligible pair families. Independent replay finds that
each fails the antineighbourhood constraint at another root.
Consequently a hypothetical marked-degree-fourteen witness has
exterior detecting rank four.

[Proof and independent exact replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7445607686)

### Exterior first Betti number four forces eight neighbour edges

At exterior first Betti number four, every period-zero polygon
bounds in the exterior. At a degree-seven nonflat root take the
triple on the union of its neighbours and the exterior. For any
order of the neighbours, gauge a detecting direction to zero on
the graph of earliest edges of actual internal triangles if it
has no periods on that graph. Its front cap splits into an exterior
chain and individual cones on period-zero cycles. Decompose each
cycle into simple polygons. Cones of polygons of length at most
four have zero defect by the eight-label boundary rank bound.
The other defects lie on a common line by the punctured-torus
theorem. The ordered graph must therefore have cycle-period
rank at least two.

Independent rational replay tests every signed triangle closure
in the 21, 41 and 65 seven-label graphs with five, six or seven
nonflat edges. No graph passes the ordered rank bound. Hence at
least eight internal nonflat neighbour edges are required.

[Cap proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7445791201) · [Seven-edge carrier analysis](omega2026torussharedside.md)

### The common defect line for arbitrary compatible cone cycles

The rank-one defect obstruction on a seven-label rank-four
complex applies to any separately bounding rational cycle with
exact periods on its supporting graph. In the additional
eighteen-triangle singular carrier, two four-edge link circles
can meet at a vertex. The exterior remainder has nineteen
edges, ten triangles and first Betti number three, with a
nonzero zero-period square class. At exterior boundary rank ten
this remainder supplies every filling and confines their defects
to its two-dimensional period plane. At boundary rank eleven
the period map on the completed exterior is injective, so both
squares individually bound and their separate four-spoke cone
defects vanish.

[Singular carrier proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7445832305)

### Three period-relation components at five neighbour edges

For a degree-seven nonflat rim root with five internal neighbour
edges, their periods span four dimensions. The dual of a coloop
and any direction carried by two incident relation edges with
cancelling coefficients have cap evaluations on the common
exterior defect line. The latter cap can be based at the common
endpoint. The dimension of these directions is five minus the
number of components in the relation support containing an edge.
Compatible internal triangles also reduce to such single-vertex
caps and lead to a contradiction. Thus all actual internal
triangles are flat. The relation support comprises three
edge-containing components, and the two-dimensional space of
single-vertex cap directions contains the triple radical.

[Cap proof and mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7445995581)

### Six neighbour edges at a degree-seven root

At marked degree fourteen and exterior detecting rank four, a
degree-seven nonflat rim root needs at least six nonflat edges among
its seven neighbours. In the five-edge case one individually bounding
cone with nonzero defect supplies a minimal cup carrier. The exterior
localization classes are all proportional to that of a relation edge
incident to the cone apex. This controls their supports outside the
punctured carrier. Modulo the exterior square of its period plane, cap
areas are linear in the spoke coefficients at one exterior vertex or in
the edge coefficients of one actual exterior triangle. The cap boundary
cancels these contributions, leaving a contraction space of dimension at
most one in place of the required three. The argument uses the original
exterior complex throughout.

[Proof and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7446221598)

### Six-label links and thirteen-label double detection

At marked degree fourteen and exterior detecting rank four, a
nonflat rim edge with six supported link labels has at most one rim
link label. Deleting the mark, the edge endpoints and its link leaves a
thirteen-label restriction on which all six independent double products
survive. The nine-label deleted footprint collapses to a graph, so
complementary relative cup vanishing gives the conclusion.

For an all-exterior link, each link vertex has supported degree at
least eighteen, and at least eighty-three actual edges join the rim to
the exterior. For a one-rim link, its rim link vertex has degree at
least nineteen. These follow from swapping a link label into the
fourteen-label triple detector. Three distinct all-exterior six-link
cores force every individually bounding coherent cap defect to vanish.

[Proof and exact footprint checks](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7446296121)

### Six neighbour edges with a nonzero incident localization class

Assume six nonflat neighbour edges span the four periods and all actual
internal neighbour triangles are flat. If the exterior localization
classes of the triple span dimension two, every star-supported
direction with nonzero contraction has a centre whose incident edge
localization classes vanish. A proposed nonzero incident class reduces
to three matching edges with periods spanning the exterior punctured
torus plane. Every participating exterior edge forces an alternating
hexagon in the original signed triple localization. The independent
rational replay checks six punctures and 571 transport groups. The sole
group compatible with the two boundary arcs is excluded by localizing
at its remaining bare zero-period edge.

[Proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7446629890)

### Flat internal triangles force localization class rank two

In the degree-fourteen, exterior-rank-four degree-seven-root setting,
suppose every actual internal neighbour triangle is flat. The exterior
homology classes of the signed localizations at the nonflat internal
edges span at least two dimensions. In the rank-one case, subtract a
fixed representative of the common class before applying the exterior
filling evaluation. Normalized adjacent links differ by a bounding
coherent cone at their common endpoint. The common defect line forces
the contraction modulo that line to factor through the period sums on
components of the relation support. Three components and a nonzero
defect at an endpoint with nonzero localization class are required.
The punctured-carrier comparison excludes that configuration.

[Proof and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7446704729)

### A unique nonradical coloop at zero-incident star centres

In the rank-two six-edge case with flat actual neighbour triangles,
assume a nonradical star direction exists and every such centre is
incident only to zero-localization edges. There is exactly one
zero-localization edge whose coordinate direction is nonradical.
There can be one other zero-localization edge, whose coordinate
direction is the triple radical. Two nonradical such edges force
a disjoint two-edge path and four-cycle. The reverse cap and the coherent
five-label polygon calculation then force the localization rank to be
one. This leaves the one-nonradical-coloop alternatives.

[Proof and exact polygon check](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7446855366)

### Star-supported contractions vanish at six neighbour edges

At marked degree fourteen with exterior rank four, assume the six
nonflat edges among a degree-seven root's neighbours span the four
periods and the actual neighbour triangles are flat. Every scalar
direction supported on one neighbour star is in the triple radical.
The rank-two zero-incident branch reduces through the reverse cap
to six exceptional period planes on five neighbour labels. Their
three coherent polygon directions cannot share an exterior apex.
They require three pairwise disjoint bare exterior edges, leaving a
fourth bare edge unused in the nonflat localization. Omitting one
of its endpoints produces a nine-label restriction with period
rank at most three, contradicting injectivity.

[Proof and independent rational replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7447070789)

### At most one nonflat actual neighbour triangle at six edges

Assume the six nonflat neighbour edges span four periods. The
common exterior defect line bounds the dimension spanned by
star-supported scalar directions by two, including in the presence of
actual nonflat triangles. Two distinct nonflat triangles would supply
the two period relations. Pairwise cancellations on their unshared
edges and coloop directions give four star directions for disjoint
relation supports and three for supports sharing an edge.

If the sole nonflat triangle has two nonflat sides, their signed
exterior localizations combine into one closed coherent cone at their
common vertex. Together with the four ordinary cones there are five
period coordinates of rank four. The relation support has at least
three components when positions are joined only at a shared
available apex.

[Proof and independent check](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7447224273)

### Exterior localization chain rank at least four without a detecting star

In the six-edge flat-triangle case with every star-supported scalar
direction radical, the exterior localization classes span two dimensions.
Their actual support graph is connected, has at least six independent
cycles, and contains a nonzero exterior triangle boundary from the linear
span of the localized chains. At least three neighbour vertices have two
independent incident localization classes. Their actual common potentials
provide the chain-rank obstruction.

If the chain span had dimension three, its one-dimensional boundary
kernel would supply disjoint missing edge sets for at least three
distinct coherent apex planes. The period rank and the overlap graph
cycle counts force three four-vertex supports with pairwise intersection
one. Such supports need at least nine labels. Consequently the
localization chains have rank at least four, and the exterior boundary
kernel has rank at least two.

[Exterior graph and actual coface bounds](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7447378180)

[Chain-rank-three exclusion and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7447461069)

### At least six exterior labels in the no-star localization support

Five exterior labels would give a complete graph with period rank at
most two. Group the two remaining labels' spokes by their periods
modulo that plane. The single-label spoke terms give a linear boundary
correction. The residual triangles using both labels have constant
reduced area in each coset and cancel by the signed exterior boundary.
The contraction would have rank at most one. The related one-spoke
calculation also controls fillings on six labels with at most two
edges outside the period plane.

[Proof and symbolic incidence checks](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7447607406)

### Period rank and the localized cap boundary at six neighbour edges

In the six-edge branch with flat actual neighbour triangles and no
nonradical star direction, the exterior localization graph has
circulation-period rank at least two. A rank-two period plane lies in
the three-plane supporting the triple. The proof cones the graph only
in the quotient by its period image. A surviving projected double
cup forces an actual exterior torus puncture. Compatible coordinate
gauges on the puncture and the localization graph reduce the original
cap evaluation to at most two independent area directions.

[Quotient-cone and puncture proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7447711985)

Circulation-period rank at most two forces all seven exterior labels
into the localization graph. For a graph on six labels, a signed
spoke correction controls fillings across the seventh label and
bounds the reduced area rank by one. At the other end, when the chain
span and circulation-period image both have dimension four, the
triple radical has zero localized cap boundary as a rational chain.
This uses coherent two-apex support overlaps and the small graph of
possible radical coordinates.

[Spanning and radical arguments](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7447775740)

### Mixed exterior area and equality at period rank two

Gauge the spanning exterior localization graph into its rank-two
period plane. Each actual triangle with two edges outside that plane
joins incidences of equal outward quotient period. After orienting
those incidences, the mixed area of a filling using only these
triangles is a signed sum of circulation periods on a bipartite
graph of tail and head incidence components. The triangles with
three outside edges supply the remaining terms through the signed
component sums of their boundaries.

The triple requires two independent mixed area directions. At most
eight outside edges cannot supply those directions. The equality
case therefore has all twenty-one exterior edges, with exactly
nine outside the period plane and twelve in the localization graph.
The localization chains span the four-dimensional kernel of its
period map. The mixed filling evaluation is injective on the
two-dimensional exterior boundary subspace, so the triple radical
has zero localized cap boundary as a chain.

[Signed area transfer and turn-graph bound](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7447826453)

[Seven- and eight-edge exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7447975537)

### Exterior period rank two is impossible

At the nine-edge equality the bad graph is connected on all
seven exterior labels. In the good localization graph every
graph triangle has nonzero full period. Each local comparison
graph of good turns between bad spokes is a forest. These
restrictions follow from injectivity of the reduced filling
evaluation and compatible triangle addition on existing edges.

Exactly two actual triangular faces with three bad sides can
contribute. The productive refined incidence graph has six or
seven bad edges. The exact rational incidence screen covers all
label identifications and turn trees. Twelve dependent face
systems have good-boundary rank one. The other two force a
zero-period good triangle. Thus the circulation-period rank
in the six-edge flat-triangle branch is at least three.

[Rank-two exclusion and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7448114521)

### A rank-three period image equals the triple plane

The last rank-two case also has a rational chain proof. Its two
triangles with three outside edges require a productive incidence
component with six or seven edges. Counting the actual labels of
their directed paths leaves a shared-edge comparison. The compatible
tetrahedral boundary removes the two coefficients. If three such
triangles occur, their boundaries span the bad graph's cycle space
and a single potential eliminates the mixed area.

For distinct three-planes in the four-dimensional period space,
the projected contraction still requires two mixed directions.
The spanning localization graph then has at least thirteen edges.
With at most eight remaining exterior edges, the triangle boundary
and path counts exclude those two mixed directions. The surviving
flat-triangle cases have period rank three aligned with the triple
plane or period rank four.

[Plane alignment and analytic rank-two proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7448153140)

### Chain rank four at exterior period rank four

If two coherent apex planes span the localization chain space,
their support graphs overlap in at most two edges or in a triangle.
After gauging a coherent sum to zero, only the canceled overlap
edges can contribute to the difference of the three areas. Two
edges have zero area, and the triangle contributions cancel.
Thus the contraction factors through the two-dimensional boundary
space, excluding a transverse pair.

[Area additivity on the overlap](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7448329935)

The pairwise-intersecting case forces a single radical support edge
with zero localization. Deleting it leaves a triangle and two
disjoint edges. The radical edge joins the triangle to an isolated
edge or joins the two isolated edges. The three triangle localization
chains are independent and their union has one nonzero period
direction, the circulation of the neighbor triangle. Their supports
are connected, meet pairwise and have empty triple intersection.

[Two marked graphs and the independent enumeration](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7448372867)

The same overlap bound applies when the number of exterior labels
minus their period rank is at most three. At chain rank four it
also puts the aligned rank-three branch on six exterior labels
into the two marked graph types. Their two nonzero localizations
outside the neighbor triangle cannot share a potential.

[General two-space cover obstruction](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7448538341)

### A single nonflat neighbor triangle has one flat side

The actual triangle equations give one potential on all three
open localization supports. Their closed differences obey the
same linear identity in chains and in corrected areas. If all
three sides are nonflat, changes of basis on the two effective
triangle periods and the common-apex carrier argument contradict
rank three of the cap evaluation. Two nonflat sides leave three
necessary support patterns, with the triangle difference based
at the common endpoint.

[Three-side exclusion and the remaining support patterns](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7448569780)

### The same two graph types at aligned period rank three

With seven exterior labels a coherent two-space cover can have an
area defect only when its overlap is a three-edge matching. The
defect forces opposite cyclic orders of the transport paths. Their
union gives the nine cross connections between two triples of
labels, with at most one connection running through the seventh
label. The matching periods span a plane inside the triple plane.

A common spoke correction controls the exterior filling even when
the subdivided connection has a bad direct cross edge. Each side
then has at most one residual term, and their signed coefficients
must cancel on that cross edge. Thus the reduced filling has rank
at most one, contrary to the two required directions. This excludes
the coherent cover and gives the same two marked neighbor graphs at
aligned period rank three and chain rank four.

[Matching transport and signed filling proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7448617693)

### At period rank four the triangle support spans the exterior

After gauging into the triangle period line, the two outside
localizations have the same signed chain off the triangle support.
At least two of its components have nonzero boundary. Six triangle
support labels would leave only two endpoint identifications and
force the same retained chains. This remains true when the outside
chain visits one additional label, by a gauge at that label.

On seven labels, a boundary with four or five nonzero entries forces
the three cyclic triangle coefficients of the nonradical dependency
to sum to zero. Six entries force two opposite cyclic pairings of
three outside components, two single edges and a three-label path
or triangle. The signed area identity includes the longitudinal
shifts of the two coherent potentials.

[The endpoint and area-transfer proofs](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7448876915)

Exterior period rank four is impossible at localization chain rank
four in this flat-triangle no-star case. Five nonzero entries of the
outside boundary force a common retained edge, which makes the cone
area difference zero. Four entries give six normalized supports. On
each compatible exterior filling the area of the triangle-supported
boundary lies in the transfer line, so the contraction cannot have
rank three. Six entries give opposite endpoint matchings of a
six-cycle. The 20 normalized period families have no compatible face
closure whose relative boundary space uses the exclusive edges
required by the three triangle localization homology classes.

[Four- and five-entry proofs and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7449389836)
[Six-entry proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7449494562)

At aligned exterior period rank three, the whole localization
graph also needs seven labels at chain rank four. On six labels
the three triangle localizations would be squares meeting in
two-label regions. The exact signed-chain check leaves 33 period
compatible systems, each with zero coefficients on all three
squares, contrary to the nonradical chain relation.

[Six-label aligned exclusion and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7449025387)

The triangle support also needs all seven labels at aligned period
rank three. When its six labels omit one label of the full graph,
the compatible signed transfer reduces to three isomorphic prism
patterns. Exact rational replay of the compatible exterior face
closures finds a common missing area coordinate for both cone and
exterior filling contributions. The contraction has rank at most
two, contrary to triple detection. The proof covers localization
chain rank four in the two marked neighbor graphs.

[Prism exclusion, independent replay and source](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7449213354)

For a seven-label triangle support at aligned period rank three,
seven nonzero outside boundary entries force opposite quotient
triangles. The outside components use two, two and three labels.
The exact signed support and exterior face calculation excludes
all 61 normalized families. In each compatible closure the relative
boundaries lack an exclusive edge required by the three-coordinate
homology relation.

[Seven-entry aligned exclusion and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7449639115)

Five nonzero outside boundary entries are impossible in this
aligned branch. The two boundary-active components have the
same quotient translation, and exactly one summand detours on
the two-label block. The signed exterior completion test uses
exclusive edges, the filling area and the full outside support
of any localization boundary. It excludes both uses of the
detour label in the retained chains.

[Five-entry proof, replay and source](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7449822185)

For six nonzero entries, coincident paired partitions cannot
give nonzero transfer. The case of two b-bearing blocks with
nonzero transport on every boundary-active component is also
excluded. When both b-bearing position sets are affinely
independent and the zero-boundary label is unused by both
summands, opposite cyclic pairings fail the necessary
exclusive-edge test.

[Three six-entry exclusions and replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7449792082)

The remaining aligned period-rank-three cases at localization
chain rank four are excluded as well. With four boundary entries,
a separate closed outside triangle can be removed by compatible
join-boundary changes to the actual signed triple cycle. The
remaining outside graphs on five, six or seven labels fail the
necessary area test. With six entries, the two- and three-block
quotient possibilities give fixed period tables or finitely many
exceptional specializations. The signed relative-boundary and
area tests leave no compatible detector. The last augmented-pair
closure fills an entire localization of nonzero homology.

Thus in the degree-fourteen, six-neighbor-edge flat-triangle
no-star branch, the localization chain rank is at least five.
These are exact computer-assisted proofs with independent replays.

[Four-entry aligned exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7450373844)
[Complete six-entry aligned exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7450393591)

In the two-nonflat-side triangle case, the configuration with
a bounding triangle difference and an ordinary three-edge
matching on the six other labels is impossible. Reverse
localization along a bare exterior edge gives an actual hexagon
whose endpoint potentials force the necessary area cancellation.
In the two-edge matching configuration the three participating
period relation coefficients have equal absolute value, and a
participating bare exterior edge gives a pentagon on the five
active labels. The carrier exclusions below finish the two-edge
matching case. The four-component case remains open.

[Two-side exclusion and pentagon restriction](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7449059044)

In the two-edge matching case, suppose the nine faces of a
seven-label torus puncture span the exterior boundary space.
The two original triangle links must have nonzero common
boundary. If both links are closed, the two reverse pentagon
orders and a canceled transverse edge force three disjoint
bare edges. The original link circuits connect the three
endpoints at each of two transverse levels. The matching
localizations would realize two independent transport
differences at both levels. The exact rational check on the
six punctures rules this out. With arbitrary common boundary,
the two orders also cannot use just one transverse bare edge
each if every bare edge used by the active localizations has
period outside the puncture plane.

[Signed transport proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7456066563)

In that nine-face spanning puncture case, the nonzero common
boundary also gives a contradiction. Every participating bare
edge has one of the two reverse orders, including bare edges
valued in the puncture plane. The reverse link is coherent
because its tetrahedra supply a common actual spoke potential.
The two order sets are disjoint from the common boundary
support. The only case with more than four order vertices has
three in one order, two in the other, and two boundary vertices.
At those two vertices, localizing along the flat third side
of the neighbour triangle fixes the coefficient of the joining
edge. A discrepancy with the common coefficient from the two
nonflat sides would force both matching localizations across
an edge with incompatible endpoint potentials. The fixed
coefficient instead makes one order's transverse transport
zero. Thus each order has two vertices and a single transverse
bare edge. The exact transport check excludes these remaining
placements, including a common boundary on three vertices.
The exterior boundary rank-nine case of the two-edge matching
configuration is therefore excluded.

[Complete rank-nine two-edge matching exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7456318729)

Two boundary-rank-ten carriers are also excluded in this
configuration when the carrier faces span the exterior boundary
space. The singular carrier leaves two bare edges with independent
transverse periods, so no coherent closed localization uses either.
For the torus with six spokes at its apex, the three bare edges
have one transverse relation. The two reverse orders and actual
switches between the two original triangle links put the remaining
paths at two distinct levels. Comparing paths on either level
gives a cycle in the punctured torus. There are two such cycles
with disjoint supports and independent periods. Their homology
classes would have nonzero intersection, contradicting disjointness.
[Rank-ten spanning carrier proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7456726108)

The rank-ten puncture with an additional independent exterior triangle
boundary is also impossible. The exterior period map has a
one-dimensional kernel, generated by the homology class of a simple
constituent of an active localization. Exact circuit and filling areas
leave 77 period maps capable of rank three. Actual reverse pentagon
tables and the original open triangle supports remove every placement
in which the added triangle uses two or three edges outside the
puncture. In the one-edge placements, a matching tetrahedron over a
bare transverse edge must have nonzero coefficient. The common signed
three-cycle equations force that coefficient to vanish in every
remaining assignment. This closes the two-edge matching case. The
four-component case and the full 22-vertex obstruction remain open.

[Additional triangle proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7457265522)


### Boundary rank at least eight in the four-component case

Four coherent chains in one homology class require three independent corrected
area differences. Signed divergence and transport exclude ranks through four.
At rank five a universal apex allows transfer of the extra triangular boundary.
At rank six the remaining transverse edges are disjoint. At one of these edges
the original reverse link has two independent nonzero periods and no exterior
cofaces. At rank seven, the four-face carrier's three added triangles form a
common seam, four labels, or a five-label strip. Signed reverse links exclude
all three and the carriers with five through seven faces.

At rank eight, spanning carriers, seven-face carriers, five-face carriers with a
universal anchor, and six-face carriers with first Betti number two are excluded.
A four-face carrier must have one rank-four transverse component with a full
primitive on its basis. No nonplanar face admits an original anchor coface.
An all-exterior tetrahedron must contain a transverse edge. Without such a
tetrahedron, the original face moments give a coherent filling on at most six labels.

[Rank-seven proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7459701255) · [Spanning carriers](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7460669515) · [Five-face proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7460902230) · [Six-face proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7462145931) · [Four-face component proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7462620420) · [Rank-four primitive proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7463026453) · [Rank-three exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7463385140) · [Independent face exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7463655321) · [Transverse tetrahedron necessity](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7464052583)

### Higher localization chain ranks with minimal apex supports

At localization homology rank two, a coherent rank-two apex on
five exterior labels has support $K_{2,3}$ after compatible
triangle completion. Connected covers by these apices add at
most two support edges for each increase in the dimension of
the signed cycle span. When the covers span all six nonflat
localizations, the only attainable edge-bound equality at
chain ranks five and six has six exterior labels, chain rank
six, and 14 edges. Across its 14 period tables the combined
cone and filling area has rank at most one.

The same minimality assumption on the degree-two apices also
excludes two disjoint triangles, a triangle with a three-edge
path, and a square with a two-edge path. The signed tests use
the actual intersection of the localization chain span with
the exterior boundaries. The cap minors vanish at maximal
period rank and at the retained rank-three specializations.
These are conditional rational computer-assisted exclusions.

[Minimal-apex and two-triangle reductions](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7450445441)
[Connected cover, triangle-path and square-path proofs](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7450727059)

For a pentagon and an isolated edge, the five minimal pentagon
apices already bound the cap rank on the codimension-one subspace
where the isolated coordinate vanishes. A coherent single cone
handles circulation rank zero. The sparse missing-edge argument
handles rank two, and exact signed area minors handle the 35
remaining rank-one tables. The 649,688 compatible face closures
all have restricted cap rank at most one, so an arbitrary isolated
localization cannot produce the required rank three.

[Pentagon proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7450875270)

The five-coordinate cap bound also holds for any five
localizations covered by at most four connected minimal
rank-two apices whose incident edges are all selected.
The extra seven positive-period tables have 42,502
compatible face closures with vanishing two-by-two
minors of the actual signed cap.

For a completed coherent exterior support with at least
two homology directions, a nonzero cone-minus-filling area
requires a seven- or eight-vertex triangulated torus carrier.
On the seven exterior labels, only three nine-edge
triangle-free subdivisions of $K_4$ can carry this local
defect. An actual three-dimensional apex span in the
detector has zero defect on its whole coherent support,
since a nonzero defect would evaluate nontrivially on its
radical localization boundary. The two-dimensional
homology-image hypothesis concerns the exterior after
compatible triangle completion.

[Five-coordinate proof and coherent support classification](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7451021654)

Four localizations covered by the minimal apices of a square
or by at most three connected minimal rank-two apices have
zero cap on their supported scalar relations. The ten signed
support tables include all shorter connected covers. The four
period-line tables have 256,747 compatible face closures with
identically zero filling areas. The other tables have coherent
support and zero defect. The remaining two coefficients
therefore cannot yield cap rank three.

The actual detector excludes every coherent area defect whose
support sees two exterior homology directions after compatible
completion. For a seven-vertex carrier the same corrected spoke
functional controls all coherent circuits and exterior fillings
modulo a period-plane exterior square. For an eight-vertex carrier
the two extra coherent chords leave only two possible independent
quotient periods, and no zero-period localization uses their
edges. This rules out any cover of the six localization coordinates
by two coherent families, including two collectively coherent
disjoint nonflat triangles with arbitrary coherent supports.

[Four-coordinate proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7451090574)
[Global defect and two-family obstruction](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7451099113)

For a nonflat graph triangle whose localization support has a
circulation line $U$, its supported cap vanishes after projection
modulo $U$. A hypothetical nonzero projection produces a coherent
torus carrier in the quotient cocycle. The seven-vertex case forces
the entire original cap into one exterior-square line. In the
eight-vertex case, signed reductions leave a seven-cycle with three
shared chords. The unique support orbit has absolute chord
determinant two, so the relation cannot give the required
puncture boundary. For a nonradical relation with connected
localization supports, $U$ is the line of the oriented A-triangle
period sum, and its three oriented scalar coefficients sum to zero.
The mixed area in $U\wedge W$ remains an obstruction.

[Projected-cap proof and signed chord replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7451263128)

Three weighted square localizations with pairwise independent classes
cannot give a nonzero supported cap. In a minimal detecting chain,
adjoining their three formal polygon faces to the exterior triangles
gives a two-dimensional period image on its support. The support
either has all fifteen base edges on six labels or has at least
eighteen edges on seven labels. The common spoke correction and
the unique bad-triangle cancellation each force the entire signed
cap into the exterior square of that period plane. It follows that
two disjoint nonflat triangles cannot have square localizations
on all six edges, since both supported scalar relations would be
radical. An independent finite companion search also excludes
the mixed-area prism case.

[Three-square carrier proof and exact prism replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7451743983)

Two square circuits and one pentagon also cannot produce a nonzero
supported cap in the two-triangle branch. The proof normalizes a
singular polygon carrier and treats the remaining sparse carriers
by projected triangle cancellation or a correction on exterior
spokes. It uses pairwise coherence of the three companion
localizations and bounds the full cap rank by two. Thus two
nonflat graph triangles cannot both consist of simple localizations
of total perimeter at most thirteen.

[Perimeter-thirteen proof and independent replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7451860754)

The same branch has no nonzero cap supported on three simple
circuits. Their combined perimeter is at most fourteen because
each exterior vertex appears in at most two of the three supports.
At perimeter fourteen the sixteen-edge carrier at exterior boundary
rank nine reduces to 36 rational period placements. All companion
chain spaces have cap image of dimension at most one. At smaller
boundary ranks, cancellation of the at most two projected boundary
directions already gives full cap rank at most two.

Exterior boundary rank nine also excludes the two disjoint nonflat
triangles with arbitrary localization chains. The common localization
homology plane is the full exterior period kernel. Simple-circuit
substitution preserves nonzero supported cap and full cap rank at
least three. The proof uses the exact replay without imposing
the original detector's chain-rank or circulation-rank bounds.

[Perimeter-fourteen proof, rank-nine reduction and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7452144731)

In the marked-degree-fourteen, six-nonflat-edge, flat-actual-triangle
no-star branch, the six edges cannot form two disjoint triangles.
A homology-minimal representative of each localization in the
chosen triangle preserves all signed cap values. Each support
cycle space injects into exterior homology and intersects the
common localization plane in its own class line. A branching
support of cycle rank $r$ therefore bounds the exterior boundary
rank by $10-r$.

Parity and projected-boundary cancellation rule out the dense
branched graphs. For the $K_{2,4}$ graph, the signed paths split
into two squares, yielding an orientable surface with the same
area. The one-theta perimeter-fifteen and two-theta perimeter-sixteen
replays leave six and three signed carriers, respectively. The
compatible exterior completion forces boundary ranks eleven
and nine, exceeding the budget of eight. Together with the
simple-circuit cases, this excludes a nonzero cap on either
triangle's supported relation. The two relations are independent
and the cap radical is one-dimensional.

[Complete two-triangle proof and independent exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7452271371)

In the same no-star branch, a triangle disjoint from a three-edge
path has exactly one supported homology relation, and it spans the
full cap radical. At exterior boundary rank nine, any proposed
nonzero triangle-supported cap reduces by homology-minimal
replacement to three simple circuits. Every rank-three path lift
then forces at least two zero localization classes. Those two
singleton star directions cannot both lie in the radical.

At lower exterior boundary ranks the only additional companion
check uses the sixteen-edge period-plane carrier and a three-edge
bad path. The rank-eight simple-circuit replay bounds the signed
area image by one dimension. The branched carrier replays have
no compatible rank-eight exterior closure. In the remaining
radical-triangle case the three path periods form a basis of the
triple plane. The homology-minimal middle path support has at most
six vertices and is a simple circuit at exterior boundary rank nine.

[Triangle-and-path proof and exact replays](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7452566703)

At exterior boundary rank nine the middle circuit cannot have six
labels. Coherent transfer replaces both outer path localizations
by circuits using a pair of spokes at the seventh exterior label.
The original nine-label restriction through the marked vertex and
the two internal path vertices forces at least three periods on the
six-label rim. The exact closure test in the four dihedral cases
retains 44 exteriors with nonzero path cap. All 19,764 coherent
companion lifts have cap rank one.

[Six-label proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7452952240)

The five-label case also fails. Coherent replacement reduces the end
supports to elementary detours through one or both off-rim labels.
The two potentials must differ on a shared off-rim vertex. When both
detours use both off-rim labels, their common edge forces the same
potential difference at the two labels. Up to symmetry there are 19
types. The compatible closure and companion replay covers 1,636
exterior placements with nonzero path cap and 787,248 lifted triples.
Their cap ranks are at most two. Thus at exterior boundary rank nine
only the square middle circuit remains.

[Five-label proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7452994340)

At exterior boundary rank eight the homology-minimal middle support
cannot branch. A branching support has cycle rank two and is one of
three theta graphs. The two theta cycles and one elementary detour
from each end of the path span four chains with one boundary
relation of nonzero cap. The exact closure calculation on the 32
noncoherent detour types retains 52 exterior placements. All 30,991
companion lifts have cap rank one, even allowing the whole
three-dimensional exterior period kernel in the lift.

[Rank-eight theta proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7453094307)

At exterior boundary rank eight the six-label middle circuit is
also excluded. A zero-period rim image of dimension two supplies
the earlier theta case by adjoining an opposite chord. A
one-dimensional rim image reduces the two end supports to disjoint
groups of two or three spokes. There are 11 types. At a
five-dimensional universal period quotient the extra kernel line
can produce new coherent cycles only along the finitely many
simple-cycle period directions. For all other lines the universal
tagged cap bound projects to the actual table. The exact replay
bounds the cap rank by two throughout, leaving only four- and
five-label middle circuits at boundary rank eight.

[Rank-eight hexagon proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7453282985)

The middle square is excluded at exterior boundary rank nine. The
two elementary end detours can return to a single rim label through
all three off-rim labels. Of 121 symmetry types, 24 have globally
coherent potentials. The other 97 have at most two universal period
directions on the support union. The replay allows dependence between
those directions and bounds the cap rank by two on all 22,665
nonzero-path-cap placements. With the pentagon and hexagon excluded,
the whole radical-triangle and three-edge-path branch is impossible
at exterior boundary rank nine.

[Square exclusion and full rank-nine proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7453324781)

The pentagon is also excluded at exterior boundary rank eight.
Each end class can be carried by at most two elementary detours
plus a multiple of the middle class. The two-detour case spans
the whole three-dimensional exterior period kernel. When each
end needs one detour the universal period table is five-dimensional
and the remaining quotient line is covered by its generic and
exceptional simple-cycle cases. All 586 detour types give cap
rank at most two. Only the square remains at boundary rank eight.

[Rank-eight pentagon proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7453500926)

At exterior boundary rank seven the homology-minimal middle
support has cycle rank at most two. A rank-three support would
be the complete bipartite graph with parts two and four or the
complete bipartite graph with parts three and three minus an
edge. The detour reduction has six symmetry types. Every one
of the 4,939 closures fails the required detour homology rank.

[Rank-seven branching exclusion and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7453699211)

The six-label theta supports at exterior boundary rank seven are
excluded as well. An extra independent zero-period rim chord
would give the preceding cycle-rank-three obstruction. With rim
homology rank two the outer chains reduce to the two spoke groups
at the seventh label. Across 42 types, 445,162 closures fail
homology and 12 have zero signed path cap. The only possible
branching middle graph now has five labels.

[Rank-seven six-label theta proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7453752264)

The five-label theta is also excluded at exterior boundary rank
seven. Each side can be reduced to a graph whose cycle space
injects into the four-dimensional period kernel and has dimension
three or four. This gives 123 pairs up to symmetry. Side homology
eliminates 556,363 closures and 1,544 have zero universal path cap.
The 748 enlarged cap bounds across the remaining 21 placements
have rank one. Only simple middle circuits remain at this
boundary rank.

[Rank-seven five-label theta proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7453795361)

At exterior boundary rank seven the middle hexagon also fails.
Any independent zero-period chord would give the six-label theta.
The two disjoint spoke groups then reduce to the same 11 wheel
types. Homology eliminates 654,607 placements, and the 162
remaining universal signed path caps vanish before any extra
period quotient. Only the square and pentagon remain at this
boundary rank.

[Rank-seven hexagon proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7453829302)

The middle square is excluded at exterior boundary rank eight.
Each adjacent coherent support can be reduced to a bridgeless,
triangle-free graph containing the square whose cycle space
injects into exterior homology. Its cycle rank is two or three.
The intersection of the two graphs must have a component
separate from the rim for the signed path cap to be nonzero.
The exact closure replay covers the 97 pairs of two rank-two
sides and the 1,125 pairs with a rank-three side. Every surviving
candidate has cap rank at most two. Together with the theta,
hexagon and pentagon exclusions, this rules out the radical
triangle–path branch at exterior boundary rank eight as well as
rank nine.

[Rank-eight square proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7454069843)

At exterior boundary rank six a homology-injective adjacent
coherent support of cycle rank five would be $K_{3,4}$ with one
edge deleted. After gauging its edges to zero, every internal
edge of either part has nonzero period, as its two or more
common neighbors would otherwise fill a support four-cycle.
Only ten exterior triangles can have zero period. The six
independent boundary rows and the five support cycles fix the
period quotient. Of 135 distinct closures, 39 survive the
compatibility filter and every one has cap upper rank zero.
Consequently each adjacent homology-injective support has
cycle rank at most four when the exterior boundary has rank six.

[Rank-six saturated support proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7454111934)

At exterior boundary rank seven a homology-injective adjacent
coherent support of cycle rank four fixes the period quotient
once the seven independent boundary rows are chosen. The five
triangle-free support types give four closures whose coherent
cap upper bound reaches three. Their 88 pairs of coherent cyclic
cores include only 24 with a nonzero common class and a common
localization plane. In each such pair the signed cap is zero.
Thus the reduced adjacent supports have cycle rank at most three
at exterior boundary rank seven.

[Rank-seven saturated support proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7454179523)

The middle pentagon is excluded at exterior boundary rank seven.
The two off-rim labels have independent rim neighbor sets and
disjoint rim neighbor sets when joined to each other. The
bridgeless triangle-free support census gives 151 noncoherent
pair types. Their exact period and signed-cap checks leave no
rank-three cap. Only the middle square remains at rank seven.

[Rank-seven pentagon proof and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7454276072)

For a middle square at exterior boundary rank seven the exact
closure replay excludes all 2,646 pairs with a side of cycle rank
three or four. Every surviving placement has cap upper rank at
most two. The 97 pairs with both side cycle ranks equal to two
are excluded by the two-cone carrier argument below, completing
the rank-seven square exclusion in the radical triangle–path branch.

[Rank-seven square with a larger side](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7454346504)

### Coherent transfer at low exterior boundary rank

On at most seven exterior vertices, a triangle-boundary span
of rank at most seven forces alternating cup evaluation to
vanish on every exterior closed two-chain. This holds for any
vector cocycle, including the universal periods before
specialization. At the same boundary rank, coning a coherent
graph gives the same signed area as an exterior filling of its
boundary.

Indeed, choose a two-cycle of minimal face support with
nonzero alternating evaluation. Its support is connected and
has a one-dimensional two-cycle space. For its vertex, edge
and face counts $n,e,f$, nonzero evaluation forces
$e\ge f+n$, and every edge lies in at least two faces, giving
$3f\ge2e$. Hence $e\ge3n$. At seven vertices equality gives
21 edges, 14 faces and boundary rank 13. For the coherent cone
comparison use one auxiliary vertex. A nonzero seven-vertex
carrier then has eight independent exterior faces. At eight
vertices, the apex meets at most seven edges. If it meets
$f_t$ faces and $s_t$ edges, the excess incidence
$2f_t-2s_t$ is at most $3f-2e\le f-16$. Thus there are at
least nine independent exterior faces. Both possibilities
contradict the boundary rank bound.

### Exterior boundary ranks at most five in the radical path branch

A nonzero path cap gives a two-cycle in the exterior with two
nonadjacent coherent cone apices. The edge incidence bound
forces at least four independent exterior faces. At rank four,
equality makes a minimum nonzero carrier an eight- or
nine-vertex triangulated torus in which both apex links meet
every exterior carrier vertex. The exact carrier census leaves
one eight-vertex case compatible with a nonzero middle class.
Its four exterior faces are on five labels that span a complete
graph in the carrier. A localization class has representatives
on both coherent sides. The coefficients outside the face
support agree, so each such used edge belongs to both sides.
Gauging the first side shows that all used periods belong to
the carrier's two-dimensional period space. The signed cap
therefore has rank at most one.

At rank five, a minimum carrier has at most two units of
excess edge incidence. Degree-three edges cannot occur.
If five faces are exterior, their boundaries span the exterior
boundary space and the same two-dimensional support argument
applies, including the case of a single degree-four apex
spoke. A carrier with four exterior faces reduces to the same
eight-vertex torus. If the extra compatible triangle has a
period outside the carrier plane, any localization using its
boundary uses at least two of its edges in one coherent
support. Their potential extends across the third edge.
Subtracting that boundary and its filling preserves the
signed cap. This excludes exterior boundary ranks zero through
five in this branch.

[Rank-four exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7454539919)
[Rank-five exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7454577038)

At exterior boundary rank six the minimum nonzero two-cone
carrier cannot have six exterior faces. The carrier's period
image, or the period image of its normalizing torus, is
two-dimensional. After gauging the carrier, any remaining
periods outside that plane occur at a single vertex and agree
modulo the plane on spokes oriented away from it. The
transverse part of a coherent cycle's signed area is linear in
its exceptional spoke coefficients. It cancels in the cap
against the same contribution of the filling triangles, so the
cap has rank at most one. The other rank-six minimum
carriers have four or five exterior faces.

[Six-face carrier exclusion](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7454779140)

The rank-six case with five exterior carrier faces is also
excluded. There is one additional filling triangle beyond
the carrier. If it has periods outside the carrier plane,
any localization using its boundary contains at least two
of those edges, and the potential extends across the third.
Subtracting the triangle removes the transverse periods
without changing the signed cap.

With four exterior faces, the same eight-vertex torus leaves
two additional filling triangles. They can be removed by
coherent transfer unless a common transverse edge cancels,
leaving one transverse edge from each triangle. A shared
endpoint reduces to the exceptional-spoke area calculation.
For disjoint surviving edges, any coherent cycle using one
uses both. The signed area modulo the alternating square of
the carrier period plane then depends only on the potentials
at their four endpoints. Pairwise coherence of the triangle
localizations fixes a common endpoint-area vector. All
remaining transverse areas, including the filling corrections,
therefore span at most one dimension. The full cap has rank
at most two, excluding exterior boundary rank six.

[Complete rank-six exclusion and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7454991474)

### Rank-seven square exclusion in the radical triangle–path branch

Work over $\mathbb Q$ at exterior boundary rank seven. In each
of the remaining 97 square pairs, both coherent path sides have
cycle spaces mapping isomorphically onto the same homology plane
$H$. Let $L$ be the first side, $c$ the common middle square with
nonzero homology, and $\ell$ the nonzero path-cap line. The
low-boundary coherent transfer lemma makes filling-corrected
cone-area differences independent of the filling and of
representatives within the fixed coherent graphs. Comparing
with representatives in $L$ therefore defines a linear residual-area
map $D_J:H_J\to(\bigwedge^2 V)/\ell$ for every coherent apex
graph $J$, where $H_J\subseteq H$ is the subspace it carries
and $V$ is the period space.

If $D_J$ had rank two, $J$ would carry all of $H$, and comparing
$c$ with a homologous cycle in $J$ would give a nonzero two-cone
carrier. Minimize the face support with a fixed nonzero scalar area
evaluation. Its carrier is connected and has $b_2=1$ and $b_1\ge2$, and uses both apices by coherent transfer.
Write $n,e,f$ for its vertex, edge and face counts and $r$ for
its exterior face count. Put $\eta=e-f-n=b_1-2\ge0$ and
$\varepsilon=f-2n\ge2\eta$, using double edge incidence.
The square apex has four spokes and the other at most $n-2$,
so excess incidence gives
$r\ge n-2+\varepsilon/2+\eta$. The exterior face boundaries
are independent, hence $r\le7$. The nonadjacent apices and
$e\ge3n$ force $n=8$ or $9$, so $\eta=0$ and $r=6$ or $7$.
The carrier period image $U$ is therefore two-dimensional.

Gauge the periods to zero on $J$. If $r=7$, the exterior
carrier faces form a boundary basis, and the second apex misses
at most one exterior carrier vertex. The carrier periods lie
in $U$ except possibly on edges oriented away from that vertex,
where they share a coset modulo $U$. As in the rank-six proof,
the transverse area is an edge-linear functional and cancels
between coherent cycles and their filling. If $r=6$, the second
apex meets every exterior carrier vertex, so all carrier periods
lie in $U$. One further exterior triangle completes the boundary
basis. If it has transverse periods and a nonzero coefficient in
the filling, at least two of its edges occur in the $L$
representative. Extend the coherent potential across its third
edge and subtract that coefficient times its boundary and filling
together, preserving signed area. Thus this fixed carrier puts
all comparisons on $H$ in the common line $\bigwedge^2 U$,
contradicting rank two for $D_J$.

Every coherent apex graph consequently has residual image of
dimension at most one. Any two of the companion triangle's
localization cycles share an actual apex; their residual areas
lie in that apex's image. The three residual areas therefore
span at most one line. In each signed cap relation, replace the
triangle's localized cycles by representative cycles on the
first path side $L$ with the same exterior homology, adjusting
the exterior filling accordingly. The change is the sum of
their residual areas modulo $\ell$. The remaining relation is
supported on the two original path sides. Their cycle spaces
meet in the square line, and their cone evaluations agree on
it, so the sum defines one linear area map on the three-dimensional
chain span. Filled path relations lie in the one-dimensional
kernel of its homology map to $H$. Filling area is well-defined
there by exterior vanishing, so the corrected area lies in
the line $\ell$ spanned by the original nonzero path cap.
The full signed cap has rank at most two, contrary
to the required rank three. This excludes exterior boundary rank
seven. The two-dimensional zero-period localization plane and
the four-dimensional period image give exterior first Betti
number at least six. There are at most fifteen independent
exterior circuits, so the boundary rank is at most nine.
The previous exclusions at ranks zero through six, eight and
nine now cover the entire marked-degree-fourteen radical
triangle–path branch. The full conjecture remains open.

[Complete rank-seven proof](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7455543789)
