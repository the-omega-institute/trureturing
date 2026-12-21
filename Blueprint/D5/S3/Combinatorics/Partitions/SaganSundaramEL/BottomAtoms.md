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

For d > 0 and n = dm, every cover from the sorted atom with endpoint at or below the target determines a unique separator. This separator is a good cut. Its strict label is N−g, where N is n choose two and g counts good cuts to its right. Both the strict and weak first-merge labels are strictly greater than the bottom label of the sorted atom.

**Theorem 1.3 (A feasible descent from every other atom).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.other_atom_has_bad_first_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.other_atom_has_bad_first_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

For d > 0 and n = dm, every atom below the target that differs from the sorted one has a bad cut whose deletion gives an actual cover at or below the target. Its strict first-merge label is b, the number of bad cuts to its right. Both the strict and weak first-merge labels are strictly less than the bottom label of this atom.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.other_atom_has_bad_first_cover`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.sortedAtomBelow_first_cover_increases`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms.sortedAtomBelow_unique_minimum`
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals](../../Geometry/Permutohedra/RossiBottomIntervals.md)
- Dependency: [D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts](DivisibleCuts.md)
