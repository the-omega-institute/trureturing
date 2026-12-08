# Decomposing a partition with designated summands

## Abstract

Three Young diagrams, a runner index and distinct multiples of three.

A marked partition chooses one actual row in each block of equal positive row lengths. Lean uses a zero-based Fin index in each block. Yaqubi and Mirzavaziri describe the row marking and count ordered tuples of prescribed total size in section 2 and Definition 2.1. <https://arxiv.org/pdf/2611.05623v2#page=2>

The decomposition supplies the single-component coordinates for Problem 6.5. The problem asks for a statistic on ordered marked tuples of total size 3n + 2, with k at least 4 and congruent to 1 modulo 3, whose three residue classes have equal size. The authors prefer an explicit bijection on Young diagrams. Yaqubi–Mirzavaziri, arXiv:2611.05623v2, section 6, page 20, Problem 6.5. <https://arxiv.org/pdf/2611.05623v2#page=20>

**Definition 1.1 (Packed runner weight).**

$$\forall N \in \mathbb{N},\; \forall a \in \mathbb{N},\; (\operatorname{coreWeight}\left(N, a\right): \mathbb{Z}) = 2 \cdot (\operatorname{int}\left(a\right) - \operatorname{int}\left(2 \cdot N + 1\right))^{2} - (\operatorname{int}\left(a\right) - \operatorname{int}\left(2 \cdot N + 1\right))$$

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition.coreWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For natural N and a, the function computes the weight at padding 4N + 2 with runner index a. The notation int casts a natural number to an integer. The subtraction, squaring and final arithmetic take place in the integers.

**Definition 1.2 (The five decomposition coordinates).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition.Decomposition`

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition.Decomposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For each natural N, Decomposition(N) has an index a in Fin((4N + 2) + 1), three ordered Young diagrams named first, second and third, and a multiset of natural numbers called residual. The natural value of a and its natural complement in 4N + 2 are each at least N. Every residual part is positive and divisible by three, and no part is repeated. The integer cast of N equals twice the sum of the three integer-cast diagram cell counts, plus coreWeight at N and the natural value of a, plus the integer cast of the sum of the residual parts.

**Definition 1.3 (The single-partition equivalence).**

$$\forall N \in \mathbb{N},\; \operatorname{markedPartitionEquivDecomposition}\left(N\right): \operatorname{Equiv}\left(\operatorname{MarkedPartition}\left(N\right), \operatorname{Decomposition}\left(N\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition.markedPartitionEquivDecomposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For every natural N, the equivalence starts with the multiplicity split in the proof of Hao's Lemma 3.1. At each present size d, keep all copies in the ordinary partition if the first copy is marked. Otherwise, take as many copies as the one-based mark position and keep the rest in the ordinary partition. Pack the selected copies into parts of size 2d, reserving three copies for a single part of size 3d when the selected count is odd. Hao's ordinary-partition step in (3.1) uses a 2-core and two 2-quotients. Robert X. J. Hao, arXiv:2103.02135v1, Lemma 3.1, pages 7–8. <https://arxiv.org/pdf/2103.02135v1#page=7>

In the fixed-padding realization, pad the ordinary diagram to 4N + 2 rows and take a to be the size of the even beta-set runner. Decode the even and odd runners at their own lengths to obtain the first and second diagrams. Halve each even part from the multiplicity split to obtain the third diagram and retain the distinct multiples of three as the residual. The inverse encodes and merges the first two runners at the recorded lengths, doubles the third diagram's row lengths and undoes the multiplicity split. At each recovered positive multiplicity, the mark is the first occurrence if zero copies were packed, and otherwise the occurrence whose one-based position equals the packed count.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition.Decomposition`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition.coreWeight`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition.markedPartitionEquivDecomposition`
- Dependency: [D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets](FiniteBetaSets.md)
- Dependency: [D5/S3/Combinatorics/Partitions/DesignatedSummands](../DesignatedSummands.md)
