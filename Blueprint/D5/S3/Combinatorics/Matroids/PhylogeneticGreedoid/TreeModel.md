# Selected leaves, edge concavity, phylogenetic score and graded recursive matrices

## Abstract

Selected leaves, edge concavity, phylogenetic score and graded recursive matrices.

**Definition 1.1 (Selected leaves and ordered children).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.Tree`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.Tree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

A finite rooted tree has a Boolean at each leaf and a finite indexed family of children at each internal vertex. Each child edge has a score function on natural counts. The number of selected descendant leaves is the recursively computed size.

**Definition 1.2 (Selected descendant count).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.size`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.size` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The size is one or zero at a selected or unselected leaf, and the sum of the child sizes at a node.

**Definition 1.3 (Discrete edge concavity).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.Concave`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.Concave` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

At each edge the successive differences of the original edge values, indexed by the selected descendant count, are nondecreasing. Concavity is required recursively at the children.

**Definition 1.4 (The original score).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.score`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.score` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The contribution of an edge is its function evaluated at the number of chosen descendant leaves. Summing recursively adds each edge contribution once, including edges with no selected descendants.

**Definition 1.5 (The normalized exponent).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.exponent`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.exponent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Each edge contributes its value at zero minus its value at the chosen descendant count.

**Theorem 1.6 (Score and exponent correspondence).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.exponent_eq_score_empty_sub_score`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.exponent_eq_score_empty_sub_score` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For every subset of selected leaves the exponent equals the score of the empty set minus the original score of that subset. Structural induction expands the sums over children, uses the empty child intersection and subtracts the corresponding edge terms. Hence minimizing the exponent is exactly maximizing the score.

**Definition 1.7 (The generic recursive matrix).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.matrix`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.matrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

At a leaf the matrix is the identity of size zero or one. At a node, multiply a fresh generic square matrix by the block diagonal of child matrices whose rows are scaled by the corresponding edge differences as group-algebra monomials. Variables of distinct vertices are disjoint.

**Definition 1.8 (The strengthened recursive minor property).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.MinorLeadingCoefficients`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.MinorLeadingCoefficients` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For every equally sized ordered row and column choice, the determinant has zero coefficients below the column exponent, a monomial of coefficient one in its coefficient at that exponent, and degree at most one in each matrix variable at that exponent.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.Concave`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.MinorLeadingCoefficients`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.Tree`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.exponent`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.exponent_eq_score_empty_sub_score`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.matrix`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.score`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.size`
