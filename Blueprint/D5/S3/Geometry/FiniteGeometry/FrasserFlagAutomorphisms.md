# Automorphisms of expanded flag graphs

## Abstract

Expanded flag graph automorphisms are exactly incidence automorphisms with independent point-fiber permutations.

**Definition 1.1 (The expanded graph).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.graph`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Frasser, arXiv:2612.17499v1, Definition 2.2 and Theorem 4.1, starts with a symmetric 2-(v,k,1) design and expands each point to a clique of size K. The vertex set is the disjoint union of the point-coordinate pairs and the incident point-block pairs.

Distinct point clones are adjacent exactly when they have the same point. Distinct flags are adjacent exactly when they have the same block. A point clone and a flag are adjacent exactly when they have the same point.

**Theorem 1.2 (Unique incidence and coordinate permutations).**

$$\left(\operatorname{ThreePoints}\left(I\right) \land 0 < K\right) \Rightarrow \forall a : \operatorname{Aut}\left(\operatorname{graph}\left(I, K\right)\right), \exists! d : \operatorname{AutomorphismData}\left(I, K\right), \operatorname{lift}\left(d\right) = a$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Problem 3 in §6.5, p. 21 of arXiv:2612.17499v1 asks for the automorphism group and how design automorphisms extend. The classification applies to any point-block incidence relation with at least three incident points per block and K positive. In Frasser's setting the common block size k is at least three.

For K at least two, the nonsingleton classes of equal closed neighborhoods are exactly the point fibers. Flags in different blocks are nonadjacent. Two distinct flags in the same block see different points, and the neighborhood of an incident flag also contains a flag at another point of that block. For K equal to one, every flag lies in a block triangle. Distinct neighbors of a point are flags belonging to that point in different blocks, so they do not form a triangle with it.

Among flags, equality or adjacency recovers the block classes. An edge between a recovered point class and a block class exists exactly for an incident point-block pair. Each flag then has its image forced by the images of its point and block. Within a point fiber the image coordinates give a permutation of Fin K.

Conversely, applying the incidence permutations to the point and block coordinates of flags and the chosen coordinate permutations to clones preserves and reflects all three types of adjacency. Each incidence automorphism lifts by taking identity coordinate permutations.

**Theorem 1.3 (Composition in the classification).**

$$\forall d : \operatorname{AutomorphismData}\left(I, K\right), \forall e : \operatorname{AutomorphismData}\left(I, K\right), \operatorname{lift}\left(\operatorname{comp}\left(d, e\right)\right) = \operatorname{lift}\left(d\right) \circ \operatorname{lift}\left(e\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.lift_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the second automorphism first. The point and block permutations compose in that order. At a source point p, the second coordinate permutation at p is followed by the first coordinate permutation at the image of p under the second point map.

Projection to the incidence automorphism is a homomorphism. Its kernel is the product of the fiber symmetric groups, and the identity-coordinate lift is a homomorphic section. Conjugation by that lift reindexes the factors by the point permutation, giving the semidirect product.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.classification`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.graph`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.lift_comp`
