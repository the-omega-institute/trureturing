# Block determinant factorization and least-exponent estimates

## Abstract

Block determinant factorization and least-exponent estimates.

**Theorem 1.1 (Unbalanced block minors vanish).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.det_blockDiagonal_minor_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.det_blockDiagonal_minor_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

A determinant with unequal row and column counts in some block is zero, since every permutation has a factor outside a diagonal block.

**Theorem 1.2 (Balanced block factorization).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.det_blockDiagonal_scaled_minor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.det_blockDiagonal_scaled_minor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

In common block order, the balanced determinant factors into the determinants within the blocks and the selected row scalars.

**Theorem 1.3 (Prefix minimizes monotone costs).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.sum_prefix_le_orderEmbedding`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.sum_prefix_le_orderEmbedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For a nondecreasing finite cost sequence the sum on an initial interval is at most the sum on every equally sized increasing selection.

**Theorem 1.4 (The least edge contribution).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.min_edge_exponent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.min_edge_exponent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The initial interval telescopes to the difference between the edge score at zero and at its length. This is the minimum over all equally sized row selections.

**Theorem 1.5 (Cauchy-Binet for ordered subsets).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.cauchy_binet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.cauchy_binet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The determinant of a rectangular matrix product is the sum indexed by increasing intermediate embeddings of the product of the corresponding two minors.

**Theorem 1.6 (Product coefficient at the lower bound).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.coeff_mul_at_or_below`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.coeff_mul_at_or_below` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Given lower exponent bounds on both factors, the product vanishes below the sum of the bounds and its coefficient at that sum is the product of the two coefficients.

**Theorem 1.7 (Finite product lower bound).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.prod_at_or_below`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.prod_at_or_below` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The sum of the individual bounds is a lower bound on the exponents of the product. The coefficient at that bound factors and can be zero.

**Theorem 1.8 (Cauchy-Binet with outer restrictions).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.minor_mul_cauchy_binet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.minor_mul_cauchy_binet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Restricting the outer rows and columns of a product gives the sum over all increasing intermediate embeddings.

**Theorem 1.9 (Coefficient of a balanced scaled block minor).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.scaled_block_minor_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.scaled_block_minor_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

At the sum of the edge scalings and child exponent bounds the coefficient is the product of the child coefficients, with vanishing below that exponent.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.cauchy_binet`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.coeff_mul_at_or_below`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.det_blockDiagonal_minor_eq_zero`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.det_blockDiagonal_scaled_minor`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.min_edge_exponent`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.minor_mul_cauchy_binet`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.prod_at_or_below`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.scaled_block_minor_coeff`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors.sum_prefix_le_orderEmbedding`
- Dependency: [D5/S3/Quantum/Schatten/CompoundMatrices](../../../Quantum/Schatten/CompoundMatrices.md)
