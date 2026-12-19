# Transfer counts for arbitrary capacity words

## Abstract

The ordered product counts path dilates and its trace counts labeled cycle dilates.

**Definition 1.1 (Capacity-indexed transfer).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.heightTransfer`

*Formalization.* `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.heightTransfer` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Index rows and columns by the common bounded heights. The entry at row r and column s is the stars-and-bars weight of height s when r+s is within the integer threshold, and zero otherwise. The initial vector is the multiplicity of the starting height.

**Theorem 1.2 (Path lattice-point count).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_path_dilate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_path_dilate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For a path with at least two blocks, multiply the initial row vector by the capacity matrices in edge order and sum the final row entries. A first-height weight and one destination-height weight per edge contribute exactly one weight per block.

**Theorem 1.3 (Labeled cycle lattice-point count).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_cycle_dilate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_cycle_dilate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For a cycle with at least three blocks, take the trace of the ordered product including the closing edge. The closing edge contributes the weight of the first block, so all block weights occur once.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_cycle_dilate`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_path_dilate`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.heightTransfer`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers](HeightFibers.md)
- Dependency: [D5/S3/Combinatorics/Kozlov/TransferCount](../../Kozlov/TransferCount.md)
