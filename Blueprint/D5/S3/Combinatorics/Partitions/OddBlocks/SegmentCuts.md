# The first paired cut

## Abstract

Moving the first paired cut reverses the sign on pairs of restricted-growth words.

**Definition 1.1 (Adjacent cut pairing).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.stepCut`

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.stepCut` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Pair 0 with 1, 2 with 3, and so on at each level. The terminal cut is unmatched exactly when the segment length is even.

**Theorem 1.2 (The first eligible level determines the move).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.involute_at_first`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.involute_at_first` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Concatenate the two ordinary words at each common record and retain their cut. The move pairs the cut at the least eligible level and leaves all other cuts and letters fixed.

**Theorem 1.3 (Reapplying the move restores the cuts).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.involute_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.involute_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Toggling a paired cut preserves the set of eligible levels, so reapplication selects the same first level and restores its cut. If there is no eligible level, the move fixes the pair.

**Theorem 1.4 (The terminal cuts are exactly the survivors).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

A fixed object has even segment lengths and each cut at its right endpoint.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.fixed_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.involute_at_first`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.involute_involutive`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts.stepCut`
