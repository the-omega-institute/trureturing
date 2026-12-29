# Two decompositions of circular 1432 avoiders

## Abstract

The inversion neighborhoods of a 321 and 2143 avoider lead to a cut in positions or in values.

**Definition 1.1 (Inversions of an ordered word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.WordInversion`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.WordInversion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In a word on linearly ordered positions and values, two positions form an inversion when the earlier position has the larger value.

**Definition 1.2 (Upper inversion endpoints).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.upperInversionEndpoints`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.upperInversionEndpoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The upper endpoints are positions with a smaller value somewhere to their right.

**Definition 1.3 (Lower inversion endpoints).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.lowerInversionEndpoints`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.lowerInversionEndpoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lower endpoints are positions with a larger value somewhere to their left.

**Definition 1.4 (The inversion neighborhood of a position).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversionNeighborhood`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversionNeighborhood` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The neighborhood of a position consists of later positions whose values are smaller than its value.

**Definition 1.5 (Avoiding 321 in a word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.WordAvoids321`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.WordAvoids321` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A word avoids 321 if no three increasing positions carry strictly decreasing values.

**Definition 1.6 (Avoiding 2143 in a word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.WordAvoids2143`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.WordAvoids2143` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A word avoids 2143 if it has no two inversions with both positions of the first before both positions of the second and both values of the first below both values of the second.

**Theorem 1.7 (The two endpoint sets are disjoint).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversionEndpoints_disjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversionEndpoints_disjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a word avoiding 321, a position cannot be both an upper and a lower inversion endpoint. Joining the two inversions at such a position would give a decreasing triple.

**Theorem 1.8 (Upper endpoints increase).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.strictMonoOn_upperInversionEndpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.strictMonoOn_upperInversionEndpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In an injective word avoiding 321, the values at upper endpoints increase strictly with position. An inversion between two upper endpoints would make the later endpoint a lower endpoint as well.

**Theorem 1.9 (Lower endpoints increase).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.strictMonoOn_lowerInversionEndpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.strictMonoOn_lowerInversionEndpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In an injective word avoiding 321, the values at lower endpoints increase strictly with position. An inversion between two lower endpoints would make the earlier endpoint an upper endpoint as well.

**Theorem 1.10 (Inversion neighborhoods are nested).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversionNeighborhoods_comparable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversionNeighborhoods_comparable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In an injective word avoiding both patterns, the neighborhoods of any two positions are comparable by inclusion. If each neighborhood had a position absent from the other, the two source positions and the two exclusive neighbors would form 2143.

**Theorem 1.11 (A cut shared by every inversion).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversion_cut_of_avoids321_2143`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversion_cut_of_avoids321_2143` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an injective word on finitely many positions that avoids both patterns and has an inversion, there is a cut that separates every inversion. It either puts all upper endpoints strictly before the position cut and all lower endpoints at or after it, or puts all lower values strictly below the value cut and all upper values at or above it. If neither cut were available, the extreme endpoints would give two incomparable neighborhoods.

**Definition 1.12 (Two increasing position blocks).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.TwoIncreasingPositionBlocks`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.TwoIncreasingPositionBlocks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A word of length n admits a cut from zero through n such that its positions before the cut and its positions at or after the cut each have strictly increasing values. Either block may be empty.

**Definition 1.13 (A shuffle of increasing value intervals).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.ShufflesIncreasingValueIntervals`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.ShufflesIncreasingValueIntervals` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A word of length n admits a value cut from zero through n such that the subsequences below the cut and at or above it are each strictly increasing. In a permutation these subsequences list the two full value intervals.

**Theorem 1.14 (Position blocks and inversion cuts).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.twoIncreasingPositionBlocks_iff_inversion_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.twoIncreasingPositionBlocks_iff_inversion_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An injective word has two increasing position blocks exactly when a single cut from zero through its length puts the earlier endpoint of every inversion strictly before the cut and the later endpoint at or after it.

**Theorem 1.15 (Value shuffles and inversion cuts).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.shufflesIncreasingValueIntervals_iff_inversion_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.shufflesIncreasingValueIntervals_iff_inversion_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An injective word shuffles two increasing value intervals exactly when a single cut from zero through its length puts the smaller value of every inversion strictly below the cut and the larger value at or above it.

**Theorem 1.16 (Classification of 321 and 2143 avoiders).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.avoids321_2143_iff_positionBlocks_or_valueShuffle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.avoids321_2143_iff_positionBlocks_or_valueShuffle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An injective word of n positions and n available labels avoids both patterns exactly when it has two increasing position blocks or shuffles two increasing value intervals. The two descriptions may both hold. With no inversions, the whole word is increasing. With an inversion, a shared cut gives one of the two descriptions, and either kind of cut rules out both forbidden patterns.

**Theorem 1.17 (Classification using positions after the minimum).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.minimum_rooted_avoids321_2143_iff_positionBlocks_or_valueShuffle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.minimum_rooted_avoids321_2143_iff_positionBlocks_or_valueShuffle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a nonempty injective word starting at zero, avoidance of both patterns on the positive positions is equivalent to the position-block or value-shuffle description of the full word. Each forbidden pattern starts with the larger value of an inversion, so it cannot start at zero.

**Theorem 1.18 (Classification of circular 1432 avoiders).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.avoids1432_iff_minimum_rooted_positionBlocks_or_valueShuffle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.avoids1432_iff_minimum_rooted_positionBlocks_or_valueShuffle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single cycle on a nonempty label set avoids 1432 in every rotation exactly when its word rooted at zero has two increasing position blocks or shuffles two increasing value intervals.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.ShufflesIncreasingValueIntervals`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.TwoIncreasingPositionBlocks`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.WordAvoids2143`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.WordAvoids321`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.WordInversion`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.avoids1432_iff_minimum_rooted_positionBlocks_or_valueShuffle`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.avoids321_2143_iff_positionBlocks_or_valueShuffle`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversionEndpoints_disjoint`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversionNeighborhood`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversionNeighborhoods_comparable`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.inversion_cut_of_avoids321_2143`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.lowerInversionEndpoints`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.minimum_rooted_avoids321_2143_iff_positionBlocks_or_valueShuffle`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.shufflesIncreasingValueIntervals_iff_inversion_cut`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.strictMonoOn_lowerInversionEndpoints`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.strictMonoOn_upperInversionEndpoints`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.twoIncreasingPositionBlocks_iff_inversion_cut`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.upperInversionEndpoints`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge](ArcherRootedCycleBridge.md)
