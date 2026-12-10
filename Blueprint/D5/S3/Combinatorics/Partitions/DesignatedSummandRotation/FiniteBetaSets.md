# Finite beta sets and two runners

## Abstract

Finite beta sets, two-runner decomposition, signed charge and runner capacity.

Yaqubi and Mirzavaziri mark one actual row in each block of equal positive row lengths and use ordered tuples of prescribed total size (§2, Definition 2.1). Their Problem 6.5 asks for a statistic whose residues modulo 3 give three equally large classes on tuples of total size 3n + 2 when k is at least 4 and k ≡ 1 modulo 3, preferably with an explicit Young diagram bijection. See arXiv:2611.05623v2, §6, p. 20. <https://arxiv.org/pdf/2611.05623v2#page=20>

Lemma 3.1 of Hao (arXiv:2103.02135v1, pp. 7–8) gives a size-preserving bijection from marked partitions to quintuples of three even-part partitions, a staircase and a partition into distinct multiples of three. Its ordinary-partition step uses the 2-core and 2-quotient in (3.1). The finite beta-set construction below uses fixed padding and orders the runners by even positions first. <https://arxiv.org/pdf/2103.02135v1#page=7>

**Theorem 1.1 (Lower bound by rank).**

$$\operatorname{val}\left(i\right) \le \operatorname{e}\left(i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.rank_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For any natural t, any strictly increasing e from Fin t to the naturals and any i in Fin t, val(i) is the zero-based natural rank of i.

**Definition 1.2 (Finite beta sets of prescribed cardinality).**

$$\operatorname{BetaSet}\left(t\right) = \{B: \operatorname{Finset}\left(\mathbb{N}\right) \mid \operatorname{card}\left(B\right) = t\}$$

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.BetaSet` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For each natural t, BetaSet t is the subtype of finite sets of naturals with cardinality t.

**Definition 1.3 (Padded row lengths).**

$$\operatorname{PaddedRows}\left(t\right) = \{r: \operatorname{Fin}\left(t\right) \to \mathbb{N} \mid \operatorname{Antitone}\left(r\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.PaddedRows` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For each natural t, PaddedRows t is the subtype of antitone maps from Fin t to the naturals. Rows are indexed from the top and may end in zeros.

**Definition 1.4 (Encoding and decoding padded rows).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.rowsBetaEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.rowsBetaEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For each natural t, this equivalence takes PaddedRows t to BetaSet t. At each zero-based rank i in Fin t, add i to the row length at index t − 1 − i and take the finite set of the results. To decode, enumerate the set increasingly, subtract each zero-based rank in the naturals, and reverse the resulting sequence.

**Definition 1.5 (Diagrams with bounded row count).**

$$\operatorname{RowsAtMost}\left(t\right) = \{\mu: \mathit{YoungDiagram} \mid \operatorname{colLen}\left(\mu, 0\right) \le t\}$$

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.RowsAtMost` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For each natural t, RowsAtMost t is the subtype of Young diagrams whose column at index zero has length at most t, so the number of nonempty rows is at most t.

**Definition 1.6 (Encoding and decoding Young diagrams).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.betaEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.betaEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For each natural t, this equivalence from RowsAtMost t to BetaSet t takes the first t row lengths with zero padding and applies rowsBetaEquiv. The inverse decodes the padded lengths and forms the diagram with those rows.

**Theorem 1.7 (Sum of encoded positions).**

$$\sum_{b \in B}\,b = \operatorname{size}\left(\mu\right) + \sum_{i \in \operatorname{range}\left(t\right)}\,i$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.beta_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For any natural t and diagram μ in RowsAtMost t, let B be the finite set underlying betaEquiv t μ. The diagram size counts cells, and range(t) contains the naturals less than t.

**Definition 1.8 (Even and odd runners).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.splitRunners`

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.splitRunners` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For any finite set B of naturals, this returns an ordered pair of finite sets of naturals. Filter B to even positions for the first runner and to odd positions for the second. Each runner is the image of its filtered set under natural division by two.

**Definition 1.9 (Restoring the positions).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.mergeRunners`

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.mergeRunners` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

Given any two finite sets of naturals in even-then-odd order, take the disjoint union of the images of the first under q ↦ 2q and of the second under q ↦ 2q + 1.

**Definition 1.10 (The split and merge equivalence).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.runnerEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.runnerEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

This equivalence takes all finite sets of naturals to ordered pairs of finite sets of naturals. Its forward map is splitRunners and its inverse is mergeRunners on the two components in order.

**Theorem 1.11 (Cardinality after merging).**

$$\operatorname{card}\left(M\right) = \operatorname{card}\left(E\right) + \operatorname{card}\left(O\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.merge_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For any finite sets E and O of natural positions, M is mergeRunners E O and card counts members.

**Theorem 1.12 (Sum after merging).**

$$\sum_{x \in M}\,x = 2 \cdot \left(\sum_{q \in E}\,q + \sum_{q \in O}\,q\right) + \operatorname{card}\left(O\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.merge_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For any finite sets E and O of natural positions, M is mergeRunners E O. Each odd position adds one after doubling.

**Theorem 1.13 (Sum of packed positions).**

$$\sum_{x \in P}\,x = 2 \cdot \left(\sum_{i \in \operatorname{range}\left(a\right)}\,i + \sum_{i \in \operatorname{range}\left(b\right)}\,i\right) + b$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.packed_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For any naturals a and b, P is the merge of range(a) on the even runner and range(b) on the odd runner.

**Theorem 1.14 (Packed sum with even padding).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.packed_sum_sub_range_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.packed_sum_sub_range_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

Let a, b, t and h be naturals with t = 2h and a + b = t. Sum the positions in the merge of range(a) and range(b), in even-then-odd order, and separately sum range(t). Cast both sums to integers before subtracting the second from the first. The difference is 2d² − d, where d is a minus h in the integers.

**Theorem 1.15 (Residues of the signed correction).**

$$\operatorname{rem}\left(2 \cdot d^{2} - d, 3\right) = 0 \lor \operatorname{rem}\left(2 \cdot d^{2} - d, 3\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.charge_mod_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For every integer d, rem is the Euclidean remainder in the integers.

**Definition 1.16 (Decoding runners at their own lengths).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.fixedRunnerEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.fixedRunnerEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For each natural t, this equivalence takes RowsAtMost t to the dependent sum over a in Fin(t + 1) of ordered pairs from RowsAtMost a and RowsAtMost (t − a), using the natural value of a. Encode the diagram by betaEquiv, split the beta set by parity and take a to be the even cardinality. Decode the two runners as beta sets of lengths a and t − a. The inverse encodes at these lengths, merges the two runners and decodes at length t.

**Theorem 1.17 (Diagram size from the decoded runners).**

$$\operatorname{size}\left(\mu\right) = 2 \cdot \left(\operatorname{size}\left(E\right) + \operatorname{size}\left(O\right)\right) + 2 \cdot d^{2} - d$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.signed_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For any natural h and μ in RowsAtMost (2h), take the index a and the even and odd diagrams E and O from fixedRunnerEquiv (2h) μ. The imbalance d is a minus h in the integers. All three sizes count cells and are cast to integers in the identity.

**Theorem 1.18 (A column is bounded by the diagram size).**

$$\operatorname{colLen}\left(\mu, j\right) \le \operatorname{size}\left(\mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.colLen_le_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For every Young diagram μ and natural column index j, colLen is the column length and size counts cells.

**Definition 1.19 (Padding a diagram of bounded size).**

Lean statement: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.paddedDiagram`

*Formalization.* `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.paddedDiagram` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For any natural N and Young diagram μ with at most N cells, this returns μ as an element of RowsAtMost (4N + 2), with its row bound obtained from the size bound.

**Theorem 1.20 (Both runners contain at least N positions).**

$$N \le \operatorname{card}\left(E\right) \land N \le \operatorname{card}\left(O\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.runner_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi and Madjid Mirzavaziri (2026). *Partitions with designated summands: k-tuples and their congruences*. DOI: [10.48550/arXiv.2611.05623](https://doi.org/10.48550/arXiv.2611.05623). URL: <https://arxiv.org/abs/2611.05623v1>.

*Commentary.*

For any natural N and Young diagram μ with at most N cells, take paddedDiagram at N, encode it by betaEquiv at length 4N + 2, and apply splitRunners to the resulting finite set. Write E and O for the even and odd runners in that order.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.BetaSet`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.PaddedRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.RowsAtMost`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.betaEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.beta_sum`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.charge_mod_three`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.colLen_le_card`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.fixedRunnerEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.mergeRunners`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.merge_card`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.merge_sum`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.packed_sum`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.packed_sum_sub_range_sum`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.paddedDiagram`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.rank_le`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.rowsBetaEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.runnerEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.runner_capacity`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.signed_weight`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets.splitRunners`
