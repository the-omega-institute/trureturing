# Odd partitions and decorated fixed pairs

## Abstract

The odd-partition bijection supplies the decorated fixed pairs of Corollary 4.7.

**Theorem 1.1 (Minimum parity is preserved by relabeling).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.minimumParity_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.minimumParity_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Relabel each block by the natural value of its finite labels. The minimum and the number of preceding blocks are preserved.

**Theorem 1.2 (The printed target fails at one excess label).**

$$\neg (\forall m, r: \mathbb{N}, \exists f: \operatorname{Source}\left(m, r\right) \to \operatorname{LiteralTarget}\left(m, r\right), \forall P: \operatorname{LiteralTarget}\left(m, r\right), \operatorname{card}\left(\{Q: \operatorname{Source}\left(m, r\right) \mid \operatorname{f}\left(Q\right) = P\}\right) = 2^{m})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.literal_q94_false` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Source(m, r) partitions the zero-based ground set of size m + 2r into 2r odd blocks. LiteralTarget(m, r) partitions the zero-based ground set of size m + r into r blocks whose minima have the parity of their indices in increasing order of minima. At m = r = 1, the paper’s target is the single block {1, 2} in one-based labels. Two odd blocks cannot cover three labels, so this fiber has size zero and the requested size is two.

**Theorem 1.3 (Exact domain of the printed fiber statement).**

$$\forall m, r: \mathbb{N}, (\exists f: \operatorname{Source}\left(m, r\right) \to \operatorname{LiteralTarget}\left(m, r\right), \forall P: \operatorname{LiteralTarget}\left(m, r\right), \operatorname{card}\left(\{Q: \operatorname{Source}\left(m, r\right) \mid \operatorname{f}\left(Q\right) = P\}\right) = 2^{m}) \iff (\operatorname{Even}\left(m\right) \lor r = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.literal_q94_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

The literal uniform fiber property holds exactly when m is even or r is zero. For odd m and positive r, use r − 1 initial singleton blocks and one final block containing all remaining labels.

**Definition 1.4 (Odd partitions and decorated corrected targets).**

$$\forall m, r: \mathbb{N}, \operatorname{OddPartitions}\left(r, m\right) \equiv (\operatorname{Fin}\left(m\right) \to Bool) \times \operatorname{EvenMinimumPartition}\left(r, m\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.oddBlocksEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Relabel to natural labels, apply the Q9.4 bijection, and relabel the corrected target back. The two relabelings preserve the partition, its ordered minima, and the parity of its final segment.

**Definition 1.5 (Odd partitions and decorated actual fixed pairs).**

$$\forall m, r: \mathbb{N}, \operatorname{OddPartitions}\left(r, m\right) \equiv (\operatorname{Fin}\left(m\right) \to Bool) \times \operatorname{FixedPairs}\left(r, m\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.oddBlocksFixedPairEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Compose the corrected bijection with the inverse fixed-point equivalence. Every one of the m bits remains free and the pair lies on the actual signed partition carrier.

**Theorem 1.6 (Corollary 4.7 by sign reversal).**

$$\forall m, r: \mathbb{N}, \operatorname{card}\left(\operatorname{OddPartitions}\left(r, m\right)\right) = 2^{m} \sum_{0 \leq k \leq m} (-1)^{k} \operatorname{S}\left(k + r, r\right) \operatorname{S}\left(m - k + r, r\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.corollary_4_7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Acknowledgement.* Leonard Carlitz, John Riordan (1963). *The Divided Central Differences of Zero*. DOI: [10.4153/CJM-1963-010-8](https://doi.org/10.4153/CJM-1963-010-8). URL: <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00029278>.

*Commentary.*

Every moved pair cancels. Every fixed pair contributes one and has 2^m decorations. Carlitz and Riordan's equation (18), printed page 97, gives the normalized signed convolution by generating functions for even m and r ≥ 1. The involution and the odd-block bijection give the combinatorial proof on the actual carriers for all natural m and r.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.corollary_4_7`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.literal_q94_false`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.literal_q94_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.minimumParity_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.oddBlocksEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.oddBlocksFixedPairEquiv`
- Dependency: [D5/S3/Combinatorics/Partitions/OddBlocks/FiberBijection](FiberBijection.md)
- Dependency: [D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution](PartitionInvolution.md)
