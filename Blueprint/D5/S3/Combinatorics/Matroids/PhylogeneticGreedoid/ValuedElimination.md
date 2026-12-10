# Integral echelon normalization and prefix-minor residue comparison

## Abstract

Integral echelon normalization and prefix-minor residue comparison.

**Theorem 1.1 (Leading block of a lower triangular product).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.prefix_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.prefix_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Left multiplication by a lower triangular matrix acts on an initial row prefix by its square leading block.

**Theorem 1.2 (Residue determinant survives at valuation one).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.reduced_det_ne_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.reduced_det_ne_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For a determinant over the valuation subring, the residue is nonzero exactly when the valuation of the determinant is one, assuming the residue map kills precisely elements of valuation strictly below one.

**Theorem 1.3 (Residue recognizes maximal prefix valuation).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.reduced_prefix_minor_iff_of_echelon`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.reduced_prefix_minor_iff_of_echelon` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For an integral echelon matrix obtained by a nonsingular lower triangular left factor, a reduced prefix minor is nonzero exactly when the original prefix minor has maximal multiplicative valuation among column embeddings of the given size. The pivot prefix has determinant one and the leading left block contributes the same nonzero factor to every minor.

**Theorem 1.4 (Integral row normalization).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.exists_echelon`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.exists_echelon` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For any invertible square matrix over a valued field, row-by-row pivoting at an entry of maximal multiplicative valuation yields integral entries, pivot entries one and zeros below the distinct pivot columns. The lower triangular left factor has nonzero diagonal.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.exists_echelon`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.prefix_mul`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.reduced_det_ne_zero_iff`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination.reduced_prefix_minor_iff_of_echelon`
