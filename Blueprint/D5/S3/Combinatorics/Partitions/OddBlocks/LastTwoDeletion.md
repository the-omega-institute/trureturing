# Deleting the two greatest labels

## Abstract

Two-label deletion transfers the minimum between distinct residual blocks.

**Definition 1.1 (The two deletion branches).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion.sourceStep`

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion.sourceStep` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Two singleton blocks disappear together. If the labels belong to one block, delete both labels from that block. If they belong to distinct blocks and their residual union is nonempty, transfer its least element to the other residual block to make both sizes odd. The reverse operation transfers the same element back. Marks preserve the order of the deleted labels, with a repeated mark for the common-block branch.

**Theorem 1.2 (Recovery of the residual split).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion.remove_attachEnds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion.remove_attachEnds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Start with an ordered split of a subset of the ground set into two even halves and an odd-block partition of its complement. Adjoin two distinct fresh labels, one to each half, then delete them from their marked blocks. This recovers both halves and the complementary partition, including when both halves are empty. The distinct-block deletion equivalence uses this law as its right inverse.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion.remove_attachEnds`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion.sourceStep`
- Dependency: [D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers](FiberCarriers.md)
