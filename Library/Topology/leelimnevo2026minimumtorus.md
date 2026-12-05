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
