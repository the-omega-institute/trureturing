# The least bottom edge of an interval

## Abstract

Sorting each target block and slicing it into d-element blocks gives the unique minimum-inversion atom below the target.

**Theorem 1.1 (Unique minimum bottom label).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.sortedAtomBelow_unique_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.sortedAtomBelow_unique_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

List each target block in increasing order and retain the proper prefixes at multiples of d. The resulting atom lies below the target. Its bottom label counts inversions across the source blocks. Every competing atom has those across distinct target blocks and at least one additional inversion within a target block.

**Theorem 1.2 (First merges from the sorted atom).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.sortedAtomBelow_first_cover_increases`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.sortedAtomBelow_first_cover_increases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

For d > 0 and n = dm, the first feasible merge from the sorted atom has a strict label above the bottom label. Every such merge deletes a good cut. The weak label agrees with the strict label at the first merge because the source rank there is zero.

**Theorem 1.3 (A feasible descent from every other atom).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.other_atom_has_bad_first_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.other_atom_has_bad_first_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

An atom below the target that differs from the sorted one has an inversion across adjacent source blocks within a single target block. Its corresponding bad cut can be removed on the way to the target and has first-merge label below the bottom label.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.other_atom_has_bad_first_cover`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.sortedAtomBelow_first_cover_increases`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.sortedAtomBelow_unique_minimum`
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals](../../Geometry/Permutohedra/RossiBottomIntervals.md)
- Dependency: [D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts](DivisibleCuts.md)
