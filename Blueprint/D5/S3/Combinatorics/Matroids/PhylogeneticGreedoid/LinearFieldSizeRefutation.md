# A counterexample to the linear phylogenetic field-size bound

## Abstract

A concave score on 45 leaves has no prefix-minor representation over the field of order 47.

**Definition 1.1 (The linear field-size suggestion).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For every field F, totally ordered abelian group of edge scores, and finite rooted tree with selected leaf set X and discretely concave edge functions, suppose the cardinality of F is at least the number of selected leaves. Then there is one square matrix over F indexed by X such that for every subset S of X the determinant on its columns and the first |S| rows is nonzero exactly when S maximizes the original edge-score sum among all subsets of size |S|. This is the suggestion immediately preceding Question 6.2.

**Theorem 1.2 (The 45 selected leaves).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.tree_size`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.tree_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The root has three children, each having fifteen selected leaves. The edges from the root have integer score min(k, 14) minus k at count k, and the terminal edges have score zero.

**Theorem 1.3 (Concavity of the edge functions).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.tree_concave`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.tree_concave` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The successive losses on each edge out of the root are zero through the fourteenth increment and one at the fifteenth. The losses on terminal edges are zero.

**Theorem 1.4 (The maximizing 39-subsets).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.maximizes_score_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.maximizes_score_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The score is minus the number of groups selected in full. Thirteen leaves from each group give score zero. A set of size 39 therefore maximizes exactly when it takes at most fourteen leaves from each group.

**Theorem 1.5 (The first 39 rows).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.rootMinor_ne_zero_iff_linearIndepOn`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.rootMinor_ne_zero_iff_linearIndepOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Identify the pair consisting of a group and a leaf with the corresponding depth-first column. For any 39-column subset, its prefix minor is nonzero exactly when the corresponding columns of the first 39 rows are linearly independent.

**Theorem 1.6 (The rank-39 obstruction for the tree).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.no_rank39_score_representation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.no_rank39_score_representation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

A prefix-minor representation of the size-39 maximizers would realize the capped selections as bases of a 39-row matrix over the field of order 47. The three-block obstruction rules out that matrix.

**Theorem 1.7 (The linear bound fails).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/grinberg-liber-2026-phylogenetic-linear-field-size-refutation` (refuted) by `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"grinberg-liber-2026-phylogenetic-linear-field-size-refutation","declaration_gid":"D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The field of integers modulo 47 has 47 elements, which is at least 45. Specializing the proposed bound to this field and the concave tree would give one matrix for all cardinalities. Its first 39 rows would give the forbidden size-39 representation.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.maximizes_score_iff`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.no_rank39_score_representation`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.rootMinor_ne_zero_iff_linearIndepOn`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.tree_concave`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.tree_size`
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/OrderedSubsets](OrderedSubsets.md)
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization](Specialization.md)
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction](ThreeBlockRank39Obstruction.md)
