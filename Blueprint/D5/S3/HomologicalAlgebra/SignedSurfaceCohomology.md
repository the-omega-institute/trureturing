# Cohomology of cell surfaces with signs and removed faces

## Abstract

For a finite cell surface with signs and removed faces, second cohomology is computed from the orientability of the closed components, and the order of first cohomology with finite coefficients is computed from the cell counts and the numbers of components.

Finite edges E and faces F are given with two maps left and right from E to F and a sign for every edge. The sign is 1 when the two faces run along the edge in opposite directions and -1 when they run along it in the same direction. Vertices V enter through the tail and the head of each edge. The coefficients form an additive commutative group G. No connectedness is assumed, both sides of an edge may lie on one face, and any set S of faces may be removed.

These data are combinatorial incidences. A finite cell structure on a closed surface provides them, but not every such family of data comes from one: a face need not be a disc, and surfaces may be pinched together at a vertex. To apply the theorems to a topological surface, choose a finite cell structure first.

The constant sign 1 describes a coherently oriented surface and suffices for every orientable one after its faces are reoriented. A nonorientable surface needs a general sign as soon as the coefficients have an element whose double is not zero. The projective plane has a cell structure with one vertex, one edge and one face, both sides of the edge lie on that face, and the sign is -1.

**Definition 1.1 (Gradient of a vertex function).**

Lean statement: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.gradient`

*Formalization.* `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.gradient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each edge receives the value at its head minus the value at its tail.

**Definition 1.2 (Signed curl of an edge cochain).**

Lean statement: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.signedCurl`

*Formalization.* `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.signedCurl` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The curl at a face f adds the value of every edge whose left face is f and subtracts, after multiplication by the sign of the edge, the value of every edge whose right face is f.

**Definition 1.3 (Curl at the remaining faces).**

Lean statement: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.curlOff`

*Formalization.* `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.curlOff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the signed curl read only at the faces outside S. Its kernel consists of the closed edge cochains of the surface with the faces of S removed and all edges and vertices retained.

**Definition 1.4 (Orientation of a face component).**

Lean statement: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.Orients`

*Formalization.* `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.Orients` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Face components are the classes of faces joined by chains of shared edges. A choice of signs ε for the faces orients a component q when every edge e with left face in q satisfies ε(left e) = σ(e) ε(right e).

**Definition 1.5 (Closed orientable components).**

Lean statement: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.OrientableComponent`

*Formalization.* `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.OrientableComponent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are the face components that contain no face of S and admit an orientation.

**Definition 1.6 (Closed nonorientable components).**

Lean statement: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.NonorientableComponent`

*Formalization.* `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.NonorientableComponent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are the face components that contain no face of S and admit no orientation.

**Theorem 1.7 (Second cohomology).**

Lean statement: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.second_cohomology`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.second_cohomology` (`✓ std3`). ∎

*Citation.* Allen Hatcher (2002). *Algebraic Topology, Chapter 3: Cohomology*. URL: <https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf>.

*Commentary.*

Let E and F be finite, let G be any additive commutative group and let S be any set of faces. Choose an orientation of every closed orientable component. The functions on the faces outside S, modulo the restrictions of curls to those faces, are isomorphic as an additive group to a product. It has one factor G for each closed orientable component and one factor G modulo doubles for each closed nonorientable component. The isomorphism sends the class of v to the sum of ε(f) v(f) over each orientable component, and to the class of the sum of v(f) over each nonorientable component. These sums determine the isomorphism, since every function on the remaining faces extends to all faces. A component that contains a face of S contributes nothing.

A signed face is a face with a sign s, and an edge e joins (left e, s) to (right e, σ(e) s). Every chain of faces lifts to a chain of signed faces. The range theorem for curls without signs, applied to these signed faces, gives for a chain from (f, s) to (g, t) an edge cochain whose curl is s x at f, minus t x at g and zero elsewhere. All values of a component can therefore be moved to one face.

A face of S absorbs these values. In an orientable component the value that arrives is the oriented sum up to sign, and every curl has oriented sum zero. If a component has no orientation, some chain joins (f, 1) to (f, -1), and its cochain has curl 2x at f. Every curl has an even sum there, so the class of the sum modulo doubles is the only invariant.

**Theorem 1.8 (Size of first cohomology).**

Lean statement: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.card_first_cohomology`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.card_first_cohomology` (`✓ std3`). ∎

*Citation.* Allen Hatcher (2002). *Algebraic Topology, Chapter 3: Cohomology*. URL: <https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf>.

*Commentary.*

Let E, F, V and G be finite and let S be any set of faces. Let c be the number of components of the graph with vertices V and edges E, and let o and n be the numbers of closed orientable and closed nonorientable face components. Every gradient has zero curl at the faces outside S if and only if the following equality holds. The number of cosets, in the closed edge cochains, of the gradients that are closed, multiplied by |G| to the power |V| + |F minus S|, equals |G| to the power |E| + c + o, multiplied by the n-th power of the number of x in G with 2x = 0.

When every gradient has zero curl at the faces outside S, the counted quotient is first cohomology.

A vertex function has zero gradient exactly when it is constant on the components of the edge graph, which gives the number of gradients. The second cohomology gives the index of the curls, and the number of closed edge cochains is the number of all edge cochains divided by the number of curls. In a finite group, G modulo doubles has as many elements as there are x with 2x = 0. The left side of the equality is then a positive common factor times the number of gradients, and the right side is the same factor times the number of closed gradients.

The following readings are consequences and are not stated in Lean. Suppose that every gradient has zero curl outside S, that the edge graph is connected and that all faces are linked. A cell structure with disc faces on a connected closed surface satisfies all three. Write χ = |V| - |E| + |F|. If S is empty, the number is |G| to the power 2 - χ in the orientable case, and |G| to the power 1 - χ times the number of x with 2x = 0 in the nonorientable case. If S has k elements with k at least 1, it is |G| to the power 1 - χ + k in both cases. Both connectedness conditions matter. A face that is not a disc can touch two components of the edge graph. Two spheres with one common vertex have a connected edge graph, but their faces are not all linked.

The next example is computed by hand and is not part of the formal statement. Take one edge between two vertices, one face on both sides of it, the sign -1 and a group of order three. A gradient can have nonzero curl. The left side of the equality is 27 and the right side is 9.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.NonorientableComponent`
- Truth anchor: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.OrientableComponent`
- Truth anchor: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.Orients`
- Truth anchor: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.card_first_cohomology`
- Truth anchor: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.curlOff`
- Truth anchor: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.gradient`
- Truth anchor: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.second_cohomology`
- Truth anchor: `D5/S3/HomologicalAlgebra/SignedSurfaceCohomology.signedCurl`
- Dependency: [D5/S3/HomologicalAlgebra/SurfaceFaceRemoval](SurfaceFaceRemoval.md)
