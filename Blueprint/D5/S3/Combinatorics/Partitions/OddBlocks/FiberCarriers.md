# Ordered minima and even tails

## Abstract

Ordered minima, even tails, and marked blocks on finite ground sets.

**Definition 1.1 (All odd-block partitions).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.Source`

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.Source` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

All partitions of the zero-based ground set of size m + 2r into exactly 2r nonempty blocks. Each block has odd size.

**Definition 1.2 (The printed target).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.LiteralTarget`

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.LiteralTarget` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Order the r blocks by minimum. Compare the parity of each minimum with its block index. Switching both values to one-based numbering preserves this test.

**Definition 1.3 (The corrected target).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.Target`

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.Target` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

The number of positions strictly after the final minimum is even. The empty partition satisfies the tail condition.

**Theorem 1.4 (The tail and the excess have the same parity).**

Lean statement: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.tail_iff_even_excess`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.tail_iff_even_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

At positive block count the final minimum has the parity of the final block index. For a ground set of size n with final minimum at zero-based position p, the number of labels strictly after p is n − 1 − p and has the same parity as the excess m.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.LiteralTarget`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.Source`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.Target`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers.tail_iff_even_excess`
