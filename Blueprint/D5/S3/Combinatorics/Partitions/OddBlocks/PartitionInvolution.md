# Sign reversal on actual Stirling partition pairs

## Abstract

Transport of the first paired cut gives an involution on actual partition pairs.

**Definition 1.1 (The partition-pair involution).**

$$\forall r, m: \mathbb{N}, \operatorname{PartitionPairs}\left(r, m\right) \to \operatorname{PartitionPairs}\left(r, m\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionInvolute` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

The carrier contains pairs of r-block partitions of ground sets of sizes r + k and r + m − k, indexed by 0 ≤ k ≤ m. Encode both partitions by restricted-growth words, move the first paired cut, then recover each partition by equality of labels.

**Theorem 1.2 (The map restores each pair on reapplication).**

$$\forall r, m: \mathbb{N}, \forall p: \operatorname{PartitionPairs}\left(r, m\right), \operatorname{partitionInvolute}\left(\operatorname{partitionInvolute}\left(p\right)\right) = p$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionInvolute_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

The word encoding and the partition decoding are inverse. Moving the same cut back recovers both original partitions.

**Theorem 1.3 (The sign reverses on every moved pair).**

$$\forall r, m: \mathbb{N}, \forall p: \operatorname{PartitionPairs}\left(r, m\right), \operatorname{partitionInvolute}\left(p\right) \ne p \to \operatorname{sign}\left(\operatorname{partitionInvolute}\left(p\right)\right) = -\operatorname{sign}\left(p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionInvolute_sign_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

The cut moves by one in either direction, so the parity of k changes and the sign (−1)^k is negated.

**Theorem 1.4 (All survivors have positive sign).**

$$\forall r, m: \mathbb{N}, \forall p: \operatorname{PartitionPairs}\left(r, m\right), \operatorname{partitionInvolute}\left(p\right) = p \to \operatorname{sign}\left(p\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionInvolute_fixed_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

The cuts are terminal and their lengths even, so k = m is even. The second partition is discrete. This includes the empty pair at m = r = 0.

**Definition 1.5 (The fixed pairs and the corrected target).**

$$\forall r, m: \mathbb{N}, \operatorname{FixedPairs}\left(r, m\right) \equiv \operatorname{EvenMinimumPartition}\left(r, m\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionFixedEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

The first partition retains all letters in the surviving segments. Their even lengths are equivalent to minima parity together with even total excess, including the final segment.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionFixedEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionInvolute`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionInvolute_fixed_sign`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionInvolute_involutive`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution.partitionInvolute_sign_flip`
- Dependency: [D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts](SegmentCuts.md)
