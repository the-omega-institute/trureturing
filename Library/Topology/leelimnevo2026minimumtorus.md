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
