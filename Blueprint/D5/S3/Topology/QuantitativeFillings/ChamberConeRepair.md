# Weighted nonabelian repair from a chamber-transitive cone

## Abstract

A bounded counted cone and chamber symmetry give one common group-valued vertex potential with the Garland-weighted degree-one repair bound.

**Definition 1.1 (Unordered actual faces).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.Faces`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.Faces` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

For a pre-abstract simplicial complex K on any ambient type V, Faces K k consists of k-element finite sets of actual vertices whose images in V are faces of K. Actual vertices are singleton faces. Cardinality k corresponds to dimension k-1. Only the actual vertex type must be finite; unused ambient vertices may form an infinite type.

**Definition 1.2 (Purity).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.Pure`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.Pure` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

Pure K d says that every actual face is contained in a face with d+1 vertices, called a chamber. The repair theorem separately assumes that the chamber type is nonempty and that d is at least two.

**Definition 1.3 (Simplicial symmetry on actual vertices).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.SimplicialAction`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.SimplicialAction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

A group action on actual vertices is simplicial when it preserves actual faces. Inverse group elements give preservation in the reverse direction. The theorem uses a finite acting group and assumes transitivity on chambers; transitivity on edges or triangles is not required.

**Definition 1.4 (Induced face permutations).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.onFaces`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.onFaces` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

Each group element permutes the unordered k-vertex faces by acting on every vertex. The inverse permutation is induced by the inverse group element.

**Definition 1.5 (Exact chamber-incidence weights).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.weight`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.weight` (`✓ std3`).

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

The rational weight of a k-vertex face s is the number of chambers containing s divided by the product of the number of chambers and the binomial coefficient choose(d+1,k). This is the law obtained by sampling a uniform chamber and then a uniform k-element subset of it. Under the theorem's hypotheses, the weights for k=2 and k=3 are positive and each family sums to one. Faces are unordered, so no additional factor of two or six occurs. The weight is generally not uniform on edges or on triangles.

**Definition 1.6 (A cone with a genuine triangle-count bound).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.Cone`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.Cone` (`✓ std3`).

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

A Cone K R fixes an apex, one native actual-face path P_x from the apex to every actual vertex x, the nil path at the apex, and a contraction of P_a followed by the edge ab and the reverse of P_b for every nondegenerate actual oriented edge. Each contraction has a natural count at most R. Only genuine triangular faces with three distinct vertices are charged; stutters and backtracks are free. All paths, contractions and counts precede the choice of the coefficient group and labeling. Each path is finite, and there is no extra bound on intermediate path lengths.

**Definition 1.7 (Group labels on actual edges).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.EdgeLabeling`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.EdgeLabeling` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

For any group H, an edge labeling assigns an H-value to each nondegenerate actual oriented edge and assigns the inverse value on its reversal. H need not be finite or commutative.

**Definition 1.8 (Endpoint extension).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.extend`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.extend` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

The endpoint extension retains every actual edge value and assigns the identity to stutters and nonedges. The latter values do not contribute to the sums over actual edges and triangles.

**Definition 1.9 (Agreement on an unordered edge).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.EdgeGood`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.EdgeGood` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

For an unordered edge s, EdgeGood g phi s requires g(a,b)=phi(a) inverse times phi(b) for every ordered pair with s={a,b}. Reversal of an edge and inversion of its label preserve this equality.

**Definition 1.10 (Flatness on an unordered actual triangle).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.TriangleGood`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.TriangleGood` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

For an unordered triangle s, TriangleGood g s requires g(a,b) g(b,c) g(c,a)=1 for every ordered triple with s={a,b,c}. For an extended edge labeling, checking any one orientation suffices. Other orientations may conjugate or invert the raw group element; the identity indicator is invariant.

**Definition 1.11 (Edge disagreement indicator).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.edgeError`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.edgeError` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

The rational indicator is zero when EdgeGood holds and one otherwise.

**Definition 1.12 (Triangle defect indicator).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.triangleDefect`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.triangleDefect` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

The rational indicator is zero when TriangleGood holds and one otherwise. Orientation invariance is a property of this indicator, rather than equality of all raw ordered boundary products.

**Definition 1.13 (Weighted error of a common potential).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.error`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.error` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

The error is the sum over unordered actual edges of their chamber-incidence weight times edgeError. A single function phi on all actual vertices is used in every summand.

**Definition 1.14 (Weighted triangle defect).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.defect`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.defect` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

The defect is the sum over unordered actual triangular faces of their chamber-incidence weight times triangleDefect, for the same labeling used in the error.

**Definition 1.15 (Pullback of one labeling).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.pullback`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.pullback` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

For a symmetry a, the pulled-back labeling at x,y is the original labeling at a acting on x and a acting on y.

**Definition 1.16 (Forward path potential).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.potential`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.potential` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

The potential at x is the product of labels along the fixed path P_x in forward path order, using Mathlib's endpoint path weight. The nil path has product one, and concatenation multiplies products in path order.

**Definition 1.17 (The transported whole potential).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.decode`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.decode` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

For a symmetry a and vertex x, decode C g a x evaluates the fixed cone path to a inverse acting on x under the pulled-back labeling. Equivalently it evaluates the transported path from a acting on the apex to x under g. A fixed a therefore determines the potential simultaneously at every vertex.

**Theorem 1.18 (One common nonabelian repair with the exact weighted bound).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.exists_weighted_common_potential`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.exists_weighted_common_potential` (`✓ std3`). ∎

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

Let V be any type, K a pre-abstract simplicial complex on V with finitely many actual vertices, and Gamma a finite group acting simplicially on those vertices. Let d be a natural number at least two. Assume Pure K d, a nonempty chamber type, and transitivity of the action on chambers. Fix any natural R and any Cone K R. Then, for every group H and every EdgeLabeling K H, there exists one vertex potential phi such that error d g.extend phi is at most choose(d+1,3) times R times defect d g.extend. The same labeling occurs on both sides. This is a product inequality, including R=0, and has no division by R or a sampled occurrence count.

For each actual edge, signed_actual_face_factorization supplies a coefficient-independent ordered list of at most R genuine actual-face relators. Its evaluated product is the cone-path product to the first endpoint, times the edge label, times the inverse cone-path product to the second endpoint. If the edge disagrees with the common cone potential, this product is nonidentity; at least one occurrence has a defective triangle. Thus the edge error is bounded by the sum of the occurrence defect indicators, retaining repeated occurrences.

For any fixed occurrence triangle, choose a chamber containing it. A uniform element of Gamma sends that chamber uniformly over all chambers. Averaging the nonnegative triangle indicator over the images of the chosen triangle is bounded by choose(d+1,3) times its chamber-incidence expectation, even when triangles form several orbits. Sum this bound over the fixed occurrence lists and the weighted edges. The edge weights sum to one, so the sum over a in Gamma of error d g.extend (decode C g.extend a) is at most the cardinality of Gamma times choose(d+1,3) times R times defect d g.extend. An element with error at most this average yields one whole potential, with no edgewise choice of a.

The substantial cone-and-symmetry estimate is literature-attested: Proposition 3.14 of Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs cites Lemmas 1.6 and 4.3 of Dikstein and Dinur. Corollary 3.16 substitutes dimension T-2, giving choose(T-1,3). The native proof implements the degree-one repair estimate directly. Lemma 4.3 states p strictly between zero and one and a reciprocal p/R bound; at d=2 the orbit factor gives p=1, and at R=0 the reciprocal is undefined. The finite-sum product proof above covers these algebraic endpoints directly without asserting the existence of a radius-zero cone.

Source and native conventions are related explicitly. In the 2026 paper, an edge coboundary is f(a,b)=psi(b) psi(a) inverse and the displayed triangle value is f(a,b) f(c,a) f(b,c). Set g(a,b)=f(a,b) inverse and phi(x)=psi(x) inverse. Edge agreement is then exactly the native agreement. Writing A=f(a,b), B=f(b,c), C=f(c,a), the native boundary is A inverse B inverse C inverse, equal to A inverse times the inverse of A C B times A. Hence defect indicators agree, while the raw products need not agree. The 2023 paper's Section 4 evaluates a path in reverse multiplication order; with the same pointwise inversion its path value is the inverse native forward value. Its Section 2.5 separately displays the forward triangle product and the first-endpoint coboundary h(a) h(b) inverse; for those local formulas use g=f and phi=h inverse. These local conventions are not identified as equal raw products.

The 2026 paper defines h1 using distance to cocycles. The native conclusion supplies distance to a coboundary directly. If the triangle defect vanishes, every contracted comparison loop has identity value, so the fixed cone path potential agrees on every edge. Equivalently, the repair inequality gives zero error, and positivity of every actual edge weight forces edgewise agreement. Conversely any native coboundary has identity triangle boundary by cancellation. Thus degree-one cocycles and coboundaries coincide under the cone hypotheses; for positive R the repair estimate gives the usual reciprocal degree-one expansion bound. No quantitative degree-zero estimate is contained in this theorem.

## References

- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.Cone`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.EdgeGood`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.EdgeLabeling`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.Faces`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.Pure`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.SimplicialAction`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.TriangleGood`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.decode`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.defect`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.edgeError`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.error`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.exists_weighted_common_potential`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.extend`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.onFaces`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.potential`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.pullback`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.triangleDefect`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ChamberConeRepair.weight`
- Dependency: [D5/S3/Topology/QuantitativeFillings/ActualFaceRelators](ActualFaceRelators.md)
