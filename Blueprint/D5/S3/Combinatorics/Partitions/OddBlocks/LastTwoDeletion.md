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

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion.sourceStep`
- Dependency: [D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers](FiberCarriers.md)
