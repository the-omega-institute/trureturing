# One grid specialization preserves all root prefix-minor exponents

## Abstract

One grid specialization preserves all root prefix-minor exponents.

**Theorem 1.1 (Simultaneous nonvanishing on a grid).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.exists_eval_ne_zero_of_multiaffine`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.exists_eval_ne_zero_of_multiaffine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For a finite family of nonzero multiaffine polynomials, grids larger than the family size admit a common nonvanishing evaluation. Their product is nonzero with individual degrees at most the family size. This applies the product-grid lemma in Noga Alon, Combinatorial Nullstellensatz (1999), Lemma 2.1, DOI 10.1017/S0963548398003411, via Mathlib's MvPolynomial.eq_zero_of_eval_zero_at_prod_finset.

**Theorem 1.2 (Empty prefix minor).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.rootMinor_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.rootMinor_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The determinant with no rows and no columns is one.

**Theorem 1.3 (Empty normalized score).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.exponent_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.exponent_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The exponent of the empty subset is zero by recursion over child intersections.

**Theorem 1.4 (One common root specialization).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.exists_specialization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.exists_specialization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

An embedding of a set of size two to the power of the number of selected leaves into the field supplies a grid. There are exactly one fewer nonempty subsets, and every leading polynomial for the corresponding root prefix minor is nonzero and multiaffine. One evaluation keeps all those coefficients nonzero and all lower coefficients zero. The empty minor already equals one.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.exists_eval_ne_zero_of_multiaffine`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.exists_specialization`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.exponent_empty`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization.rootMinor_empty`
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors](RecursiveMinors.md)
