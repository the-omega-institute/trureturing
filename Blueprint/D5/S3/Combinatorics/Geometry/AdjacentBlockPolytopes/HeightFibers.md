# Integer dilates and their height fibers

## Abstract

Every integer point of the dilation belongs to exactly one height fiber.

**Definition 1.1 (Decomposition into height fibers).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.latticeHeightEquiv`

*Formalization.* `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.latticeHeightEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Take a nonnegative integer dilation factor and any common bound at least as large as the floored scaled capacities of the active edges. Every block meets an active edge, so each block height is at most this bound. The equivalence sends a lattice point to its height tuple and its individual block compositions. The inverse concatenates the block compositions. The edge condition is the sum of the endpoint heights compared with the floored scaled capacity.

**Theorem 1.2 (Stars and bars on a bounded height).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_heightFiber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_heightFiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

At positive block size a, the fiber at height s has cardinality binomial(s+a−1,a−1). Each coordinate of a nonnegative composition of s is at most s, so the common bound never removes an element of this fiber.

**Theorem 1.3 (Weighted height count).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_dilate_eq_heightSum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_dilate_eq_heightSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Sum over the admissible heights and take the product of the block fiber cardinalities for each tuple. This counts the actual integer points of the real dilation, including the origin at dilation zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_dilate_eq_heightSum`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_heightFiber`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.latticeHeightEquiv`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation](IntegerTranslation.md)
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges](RetainedEdges.md)
