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
