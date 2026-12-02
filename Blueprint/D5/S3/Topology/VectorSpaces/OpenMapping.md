# Complete first-countable open mapping

## Abstract

Open mapping from complete first-countable groups and topological vector spaces.

**Theorem 1.1 (From approximate images to exact neighborhood lifting).**

Lean statement: `D5/S3/Topology/VectorSpaces/OpenMapping.is_open_map_of_closure_image_mem_nhds_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/VectorSpaces/OpenMapping.is_open_map_of_closure_image_mem_nhds_zero` (`✓ std3`). ∎

*Citation.* Contributors to mccorvie/riemann-masullo (2026). *OpenMapping.lean in mccorvie/riemann-masullo*. URL: <https://github.com/mccorvie/riemann-masullo/blob/ef8ada3cd3b5ce8002f5f2d8bcbc20cec85752d7/RiemannMasullo/ForMathlib/Topology/Algebra/Module/OpenMapping.lean>.

*Commentary.*

For arbitrary universes v and w, let G:Type v be an additive commutative group with a uniform space structure, IsUniformAddGroup G, CompleteSpace G and FirstCountableTopology G. Let H:Type w be an additive commutative group with a topological space structure, IsTopologicalAddGroup H, FirstCountableTopology H and T2Space H. For every additive homomorphism f:G→H, assume f is continuous and, for every subset U of G belonging to the neighborhood filter of zero, the closure of f(U) belongs to the neighborhood filter of zero in H. Then f is an open map: the image of every open subset of G is open in H.

Choose decreasing neighborhood bases at zero. For any target point in a sufficiently small image closure, choose successive source corrections whose target errors shrink in the target basis. The additive source basis bounds every tail difference, so the partial sums are Cauchy. Completeness provides a limit in a controlled closure of the source neighborhood. Continuity and uniqueness of limits in H identify its image with the prescribed target point. The zero-neighborhood criterion then gives openness.

**Theorem 1.2 (A nonmeagre linear range forces openness).**

Lean statement: `D5/S3/Topology/VectorSpaces/OpenMapping.is_open_map_of_not_is_meagre_range`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/VectorSpaces/OpenMapping.is_open_map_of_not_is_meagre_range` (`✓ std3`). ∎

*Citation.* Contributors to mccorvie/riemann-masullo (2026). *OpenMapping.lean in mccorvie/riemann-masullo*. URL: <https://github.com/mccorvie/riemann-masullo/blob/ef8ada3cd3b5ce8002f5f2d8bcbc20cec85752d7/RiemannMasullo/ForMathlib/Topology/Algebra/Module/OpenMapping.lean>.

*Commentary.*

For arbitrary and independent universes u, v and w, let k:Type u be a nontrivially normed field. Let G:Type v have AddCommGroup G, Module k G, UniformSpace G, IsUniformAddGroup G, CompleteSpace G, FirstCountableTopology G and ContinuousSMul k G. Let H:Type w have AddCommGroup H, Module k H, TopologicalSpace H, IsTopologicalAddGroup H, FirstCountableTopology H, T2Space H and ContinuousSMul k H. For every continuous k-linear map f:G→H, if its range is not meagre in H, then f is an open map.

Given a source zero-neighborhood U, choose a smaller neighborhood V with V−V contained in U. A nonzero scalar of norm less than one has powers tending to zero. Thus countably many inverse dilations of f(V) cover the range of f. If f(V) were nowhere dense, these homeomorphic dilations would make the range meagre. Consequently the closure of f(V) has nonempty interior. Subtracting an interior point from this closure gives a zero-neighborhood contained in the closure of f(U). The additive-group lifting theorem supplies openness.

The target needs no completeness, norm, local convexity, separability or BaireSpace assumption. The source need not be Hausdorff, the map need not be assumed surjective, and neither vector space is assumed nontrivial. Nonmeagreness is measured in the full target H. Completeness is used for the correction sequence, first countability for the two sequential neighborhood bases, and the target Hausdorff condition for uniqueness of the image limit. The scalar norm provides contracting dilations; no vector norm is used.

These two results retain the general statements and proof constructions of the cited software source. They assert mathematical openness under their explicit hypotheses and make no claim of literature novelty or of an external open-problem resolution.

## References

- Truth anchor: `D5/S3/Topology/VectorSpaces/OpenMapping.is_open_map_of_closure_image_mem_nhds_zero`
- Truth anchor: `D5/S3/Topology/VectorSpaces/OpenMapping.is_open_map_of_not_is_meagre_range`
