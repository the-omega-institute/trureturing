# Adjacent interval swaps in the overlap

## Abstract

A nonidentity word in both increasing classes is determined by a single exchange of adjacent value intervals.

**Definition 1.1 (Cuts of an adjacent interval swap).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.AdjacentIntervalSwapCuts`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.AdjacentIntervalSwapCuts` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For a word of size n, three natural numbers a < b < c with c at most n delimit the two nonempty value intervals [a, b) and [b, c). Labels and positions start at zero.

**Definition 1.2 (Position cut after the swap).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.positionCut`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.positionCut` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The two exchanged blocks meet at position a + (c - b), since the upper interval of length c - b now comes first.

**Definition 1.3 (Permutation word of the swap).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.word`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.word` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Read the labels below a, the upper interval [b, c), the lower interval [a, b), and the labels from c onward, in that order. Each of the four lists is increasing.

**Theorem 1.4 (Inversions of the swap word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.word_inversion_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.word_inversion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Writing p for the position cut, a pair of positions i, j is an inversion exactly when i lies in [a, p) and j lies in [p, c). The inversions record all crossings between the exchanged blocks.

**Theorem 1.5 (When the swap word begins at zero).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.word_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.word_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

At positive size the swap word begins with its minimum label zero exactly when a is positive.

**Theorem 1.6 (When the successor avoids a decreasing triple).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.avoidsDecreasing_three_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.avoidsDecreasing_three_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For a swap word beginning at zero, the permutation sending each label to its cyclic successor avoids a decreasing subsequence of length three exactly when c = n and b = a + 1.

**Theorem 1.7 (When the successor avoids a decreasing quadruple).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.avoidsDecreasing_four_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.avoidsDecreasing_four_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For a swap word beginning at zero, its one-line successor permutation avoids a decreasing subsequence of length four exactly when c = n or both exchanged intervals have length one.

**Theorem 1.8 (Unique swap in the nonidentity overlap).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.nonidentity_overlap_iff_unique_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.nonidentity_overlap_iff_unique_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A permutation is nonidentity, splits at a position into two increasing blocks, and interleaves two increasing consecutive value intervals exactly when it is the word of a unique adjacent interval swap. The extreme inversion positions recover the two outer cuts and the position cut, which together recover the middle value cut.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.AdjacentIntervalSwapCuts`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.avoidsDecreasing_four_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.avoidsDecreasing_three_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.nonidentity_overlap_iff_unique_swap`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.positionCut`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.word`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.word_inversion_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.word_zero_iff`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification](ArcherAvoiderClassification.md)
