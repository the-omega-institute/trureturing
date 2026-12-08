# Yaqubi–Mirzavaziri Problem 6.5

## Abstract

A column rotation gives three equally sized statistic fibers on ordered marked tuples.

MarkedTuple(k,N) consists of ordered k-tuples of partitions whose sizes sum to N, with one actual row marked in each block of equal rows in each component. Empty components are allowed. [Yaqubi–Mirzavaziri, arXiv:2611.05623v2, §2 and Definition 2.1](https://arxiv.org/pdf/2611.05623v2#page=2)

**Definition 1.1 (Rotation of marked tuples).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.rotate`

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.rotate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For all natural j and N, rotate is a permutation of MarkedTuple(3j + 1,N). Group the first 3j components in consecutive triples in their original order. Apply markedPartitionEquivDecomposition to the last component. The split gives three Young diagrams of weight twice their cell counts, a staircase encoded by the runner index, and distinct positive parts divisible by three. [Hao, arXiv:2103.02135v1, Lemma 3.1, pp. 7–8](https://arxiv.org/pdf/2103.02135v1#page=7)

The fixed data are the last component's size, the runner index, and the distinct parts. Subtract the staircase size and the sum of those parts from N to obtain the mobile weight W. Rotate each triple and the three auxiliary diagrams right by the least representative of W modulo three, including zero. One right turn sends positions 2, 0, 1 into positions 0, 1, 2 respectively. This preserves both W and the total auxiliary weight. Reassemble the last component by the inverse split and restore the original tuple indexing. The inverse uses the same number of left turns.

**Definition 1.2 (Natural column-weight statistic).**

$$\forall j \in \mathbb{N},\; \forall N \in \mathbb{N},\; \forall x \in \operatorname{MarkedTuple}\left(3j + 1, N\right),\; (\operatorname{statistic}\left(x\right): \mathbb{N}) = \left(W_{1}\right)\left(x\right) + 2 \cdot \left(W_{2}\right)\left(x\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.statistic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For each zero-based column b, W_b(x) sums the sizes at position b of the marked triples and twice the cell count of auxiliary diagram b from the same split. The statistic uses these natural weights before rotation.

**Theorem 1.3 (Cube law, unit shift, and equal residue fibers).**

$$\begin{aligned}&\forall j, n: \mathbb{N},\\&(\forall x \in T,\; \operatorname{rotate}\left(\operatorname{rotate}\left(\operatorname{rotate}\left(x\right)\right)\right) = x) \land\\&(\forall x \in T,\; (\operatorname{statistic}\left(\operatorname{rotate}\left(x\right)\right): \operatorname{ZMod}\left(3\right)) = (\operatorname{statistic}\left(x\right): \operatorname{ZMod}\left(3\right)) + 1) \land\\&\forall a \in \operatorname{ZMod}\left(3\right),\; \forall b \in \operatorname{ZMod}\left(3\right),\; \operatorname{card}\left(\{x: T \mid (\operatorname{statistic}\left(x\right): \operatorname{ZMod}\left(3\right)) = a\}\right) = \operatorname{card}\left(\{x: T \mid (\operatorname{statistic}\left(x\right): \operatorname{ZMod}\left(3\right)) = b\}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.result` (`✓ std3`). ∎

*Resolves.* `Problems/yaqubi-mirzavaziri-designated-triplet-statistic` (proved) by `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"yaqubi-mirzavaziri-designated-triplet-statistic","declaration_gid":"D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For natural j and n, let T be MarkedTuple(3j + 1,3n + 2). The three clauses hold together, including at j = 0. Here card is Fintype.card of the indicated subtype, and the casts and addition in the shift are in ZMod 3. The case j ≥ 1 is the paper's range k ≡ 1 modulo three with k ≥ 4. Problem 6.5 asks for a statistic with three equal residue classes and prefers an explicit bijection on Young diagrams. [Yaqubi–Mirzavaziri, arXiv:2611.05623v2, §6, p. 20, Problem 6.5](https://arxiv.org/pdf/2611.05623v2#page=20)

Three applications return every triple to its initial position because the turn count stays fixed. One right turn adds W to the statistic modulo three. The staircase size is zero or one modulo three, and each fixed part is a multiple of three. At size 3n + 2 the mobile residue w is therefore nonzero, so w turns add w² = 1 in ZMod 3. The rotation restricts to a bijection from each residue fiber to the next.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.result`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.rotate`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.statistic`
- Dependency: [D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition](MarkedPartitionDecomposition.md)
- Dependency: [D5/S3/Combinatorics/Partitions/DesignatedSummands](../DesignatedSummands.md)
