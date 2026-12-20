# Cover deletion and cut locality

## Abstract

Deleting a cut merges two adjacent blocks and preserves the identities of surviving cuts.

**Theorem 1.1 (Covers of an ordered partition).**

Lean statement: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality.cover_iff_existsUnique_mergeAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality.cover_iff_existsUnique_mergeAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

For every natural n, ordered partition p of Fin n, and cut chain y on Fin n, the face of p is covered by the face of y exactly when there is a unique separator index of p whose adjacent merge gives y. The merge deletes that cumulative cut and preserves the other cuts. Reverse inclusion of cuts supplies the cover test.

**Theorem 1.2 (Bad cuts).**

Lean statement: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality.bad_iff_min_lt_max`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality.bad_iff_min_lt_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

For any ordered partition and any of its separators, the cut is bad exactly when the minimum element of the right block is strictly smaller than the maximum element of the left block. Both blocks are nonempty by surjectivity of the block index.

**Theorem 1.3 (Status under merging).**

Lean statement: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality.badAtRank_iff_of_good_merge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality.badAtRank_iff_of_good_merge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

Identify a cut by its cardinality. For any partition, deleting a cut that is good leaves the bad status at every other present cut unchanged.

After any deletion, an existing bad cut stays bad if it survives. Only the neighboring surviving cuts can change status, since the merge changes the blocks on those sides. If the deleted cut was good, every entry in its left block precedes every entry in its right block in the numerical order. The two extrema of the merged block then leave both neighboring tests unchanged.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality.badAtRank_iff_of_good_merge`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality.bad_iff_min_lt_max`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality.cover_iff_existsUnique_mergeAt`
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions](OrderedPartitions.md)
