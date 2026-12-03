# Fokam Souop–Bitjoka Conjecture 1

## Abstract

Every odd modulus satisfies the cyclic interval lemma. An odd cycle of order m has least isometric binary Cayley host dimension m − 1.

**Definition 1.1 (Cyclic interval).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.window`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.window` (`✓ std3`).

*Citation.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Dimension and Order Bounds for Isometric Embeddings of Graphs into Abelian Cayley Graphs, and the Abelian Dividend*. DOI: [10.48550/arXiv.2607.07939](https://doi.org/10.48550/arXiv.2607.07939). URL: <https://arxiv.org/abs/2607.07939v1>.

*Commentary.*

The interval W(i, ℓ) consists of the residues i + j modulo m for integers 0 ≤ j < ℓ. Its cardinality is ℓ when 0 ≤ ℓ ≤ m.

**Definition 1.2 (Isometric binary Cayley embedding).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.AdmitsBinaryEmbedding`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.AdmitsBinaryEmbedding` (`✓ std3`).

*Citation.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Dimension and Order Bounds for Isometric Embeddings of Graphs into Abelian Cayley Graphs, and the Abelian Dividend*. DOI: [10.48550/arXiv.2607.07939](https://doi.org/10.48550/arXiv.2607.07939). URL: <https://arxiv.org/abs/2607.07939v1>.

*Commentary.*

A dimension k is admissible if some connection set in the k-dimensional binary vector space admits an injective vertex map preserving every pairwise shortest-walk distance. The host graph is the simple additive Cayley graph for that connection set. An unreachable pair has extended distance infinity.

**Definition 1.3 (Minimum admissible dimension).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.binaryMinDimension`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.binaryMinDimension` (`✓ std3`).

*Citation.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Dimension and Order Bounds for Isometric Embeddings of Graphs into Abelian Cayley Graphs, and the Abelian Dividend*. DOI: [10.48550/arXiv.2607.07939](https://doi.org/10.48550/arXiv.2607.07939). URL: <https://arxiv.org/abs/2607.07939v1>.

*Commentary.*

The dimension is the infimum in the natural numbers over all admissible dimensions. For the cycles in the theorem the infimum is attained.

**Theorem 1.4 (Cyclic intervals and the exact minimum).**

$$\begin{aligned}(\forall m \in \mathbb{N},\; \operatorname{Odd}\left(m\right) \Rightarrow \forall X \in \operatorname{Finset}\left(\mathbb{Z}_{m}\right),\; (X \neq \emptyset \land X \neq \mathbb{Z}_{m}) \Rightarrow \exists i \in \mathbb{Z}_{m},\; \exists l \in \mathbb{N},\; l \le m \land \lvert W\left(i, l\right) \Delta X \rvert < \min\left(\lvert W\left(i, l\right) \rvert, m - \lvert W\left(i, l\right) \rvert\right))\\\land (\forall m \in \mathbb{N},\; (3 \le m \land \operatorname{Odd}\left(m\right)) \Rightarrow \left(k_{\min}\right)\left(C_{m}\right) = m - 1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.result` (`✓ std3`). ∎

*Resolves.* `Problems/fokam-souop-bitjoka-2026-odd-cycle-binary-cayley` (proved) by `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fokam-souop-bitjoka-2026-odd-cycle-binary-cayley","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Dimension and Order Bounds for Isometric Embeddings of Graphs into Abelian Cayley Graphs, and the Abelian Dividend*. DOI: [10.48550/arXiv.2607.07939](https://doi.org/10.48550/arXiv.2607.07939). URL: <https://arxiv.org/abs/2607.07939v1>.

*Commentary.*

For every odd modulus m and every nonempty proper subset X of its residues, some cyclic interval W satisfies the strict symmetric-difference inequality in the first clause. For every odd m at least three, the minimum binary Cayley dimension of the simple cycle Cₘ is m − 1.

For m = 2d + 1, if neither a window of length d nor its complement satisfies the inequality, the two bounds force the count of elements of X in the window to be |X| divided by two and rounded down. Sliding the window one position forces equal membership at the entering and leaving residues. Since d and m are coprime, membership is constant.

In any isometric binary Cayley embedding, the cyclic interval inequality turns a proper nonempty zero-sum subset of edge steps into a walk shorter than the distance between the interval endpoints. Thus the subset sums on any m − 1 edge indices are distinct, giving at least 2^(m − 1) host vertices.

Use m − 1 coordinate steps and one all-ones step to attain this dimension, with vertex labels given by their prefix sums. Reducing any host walk to a subset of steps leaves its endpoint difference unchanged and cannot increase its length. The two subsets giving that difference are the two complementary cycle arcs, so the shortest host walk has the cycle distance.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.AdmitsBinaryEmbedding`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.binaryMinDimension`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.window`
