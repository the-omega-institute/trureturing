# Automorphisms of expanded flag graphs

## Abstract

Expanded flag graph automorphisms are exactly incidence automorphisms with independent point-fiber permutations.

**Definition 1.1 (The expanded graph).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.graph`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.graph` (`✓ std3`).

*Citation.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

Definition 3.1 specifies the expansion, with Definition 2.2 giving the flag graph at K = 1. In Theorem 4.1 Frasser starts with a symmetric 2-(v,k,1) design and expands each point to a clique of size K. The vertex set is the disjoint union of the point-coordinate pairs and the incident point-block pairs.

Distinct point clones are adjacent exactly when they have the same point. Distinct flags are adjacent exactly when they have the same block. A point clone and a flag are adjacent exactly when they have the same point.

**Theorem 1.2 (Unique incidence and coordinate permutations).**

$$\left(\operatorname{ThreePoints}\left(I\right) \land 0 < K\right) \Rightarrow \forall a : \operatorname{Aut}\left(\operatorname{graph}\left(I, K\right)\right), \exists! d : \operatorname{AutomorphismData}\left(I, K\right), \operatorname{lift}\left(d\right) = a$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.classification` (`✓ std3`). ∎

*Resolves.* `Problems/frasser-2026-expanded-flag-graph-automorphisms` (proved) by `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.classification` and `D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.lift_comp`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"frasser-2026-expanded-flag-graph-automorphisms","declaration_gid":"D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.classification","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"frasser-2026-expanded-flag-graph-automorphisms","declaration_gid":"D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.lift_comp","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

Problem 3 in §6.5, p. 21 of arXiv:2612.17499v1 asks for the automorphism group and how design automorphisms extend. The classification applies to any point-block incidence relation with at least three incident points per block and K positive. In Frasser's setting the common block size k is at least three.

For K at least two, the nonsingleton classes of equal closed neighborhoods are exactly the point fibers. Flags in different blocks are nonadjacent. Two distinct flags in the same block see different points, and the neighborhood of an incident flag also contains a flag at another point of that block. For K equal to one, every flag lies in a block triangle. Distinct neighbors of a point are flags belonging to that point in different blocks, so they do not form a triangle with it.

Among flags, equality or adjacency recovers the block classes. An edge between a recovered point class and a block class exists exactly for an incident point-block pair. Each flag then has its image forced by the images of its point and block. Within a point fiber the image coordinates give a permutation of Fin K.

Conversely, applying the incidence permutations to the point and block coordinates of flags and the chosen coordinate permutations to clones preserves and reflects all three types of adjacency. Each incidence automorphism lifts by taking identity coordinate permutations.

With K = 1 and complete incidence on two points p0, p1 and two blocks b0, b1, the graph is the six-cycle in the order p0, (p0, b0), (p1, b0), p1, (p1, b1), (p0, b1). A one-step rotation sends p0 to a flag and lies outside the image of lift, which preserves the two vertex sorts. Thus allowing blocks with only two points can break the classification even for positive K.

With K = 0 and complete incidence on three points and two blocks, there are no point vertices and the flags form two disjoint block triangles. Swapping two flags in the first triangle and fixing the second is an automorphism. Fixing every flag of the second block forces the common point permutation of any lift to be the identity, which rules out the swap. Thus the classification can fail at K = 0 even with three points per block. Both examples are verified by finite adjacency enumeration.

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
