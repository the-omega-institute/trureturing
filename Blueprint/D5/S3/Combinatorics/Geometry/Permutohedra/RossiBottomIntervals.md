# The first cover in an interval from bottom

## Abstract

The blockwise increasing permutation minimizes the first label from bottom.

**Theorem 1.1 (Inversions in position order).**

Lean statement: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals.inversionCount_eq_card_positions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals.inversionCount_eq_card_positions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

For any permutation p of Fin n, its inversion count equals the number of pairs of positions i and j with i strictly below j and p(j) strictly below p(i). Applying p in both coordinates gives the bijection to the value-indexed pairs that define the count.

**Theorem 1.2 (Unique minimum inversion atom).**

Lean statement: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals.sortedAtom_unique_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals.sortedAtom_unique_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

For any ordered partition of Fin n, list the blocks in order and their entries in increasing order. The atom of this permutation covers bottom and lies below the partition. Every other permutation whose atom lies below the partition has a strictly larger inversion count.

An atom below the target lists each target block contiguously and in target order. Inversions between blocks are therefore constant. The sorted atom has no within-block inversions, and any different atom below the target has an adjacent descent inside a target block.

**Theorem 1.3 (First merges from the sorted atom).**

Lean statement: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals.sortedAtomBelow_first_cover_increases`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals.sortedAtomBelow_first_cover_increases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giovanni Rossi (2026). *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*. DOI: [10.48550/arXiv.2611.25741](https://doi.org/10.48550/arXiv.2611.25741). URL: <https://arxiv.org/abs/2611.25741v1>.

*Commentary.*

For n at least one, a first merge from the blockwise increasing atom that stays below the target deletes a uniquely determined free cut rank and has both merge-label values strictly greater than the bottom label. Each available cut is good, and that cut together with the good cuts to its right gives distinct noninverted adjacent pairs. From any other atom below the target, an available descent gives a bad merge whose label is strictly below the bottom label. These calculations use rank zero at the atom.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals.inversionCount_eq_card_positions`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals.sortedAtomBelow_first_cover_increases`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals.sortedAtom_unique_minimum`
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality](RossiCutLocality.md)
