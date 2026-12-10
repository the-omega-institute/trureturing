# Least-exponent coefficients of arbitrary recursive tree minors

## Abstract

Least-exponent coefficients of arbitrary recursive tree minors.

**Theorem 1.1 (Disjoint child variables).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.renamed_product_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.renamed_product_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

When factors use separate child variable types, the product of chosen monomials of coefficient one has coefficient one after injection into their disjoint sum. The product is multiaffine when all child factors are multiaffine.

**Theorem 1.2 (Unbalanced selections vanish).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.unbalanced_block_minor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.unbalanced_block_minor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

A row and column selection spanning unequal counts in some child has zero determinant in the child block matrix.

**Theorem 1.3 (Balanced child leading coefficient).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.childBlockMinor_balanced`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.childBlockMinor_balanced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For balanced row and column embeddings the child minor has its lower bound at the sum of child exponents and selected row costs. At that bound there is a coefficient one monomial and the coefficient polynomial is multiaffine.

**Theorem 1.4 (Least exponent across intermediate choices).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.childBlockMinor_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.childBlockMinor_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

All intermediate row choices vanish below the column exponent and have multiaffine coefficients there. Taking the initial rows in every child block attains that bound with a monomial of coefficient one.

**Theorem 1.5 (The node induction).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.node_minorLeadingCoefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.node_minorLeadingCoefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Assuming concavity on the child edges and the strengthened minor property for each child gives the strengthened minor property of the parent matrix via generic mixing.

**Theorem 1.6 (Every recursive minor).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.recursiveMinorTheorem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.recursiveMinorTheorem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

For every finite tree satisfying recursive edge concavity, every square minor satisfies the strengthened leading-coefficient property. Leaf matrices are identities of size zero or one, and the node result supplies induction.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.childBlockMinor_balanced`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.childBlockMinor_minimum`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.node_minorLeadingCoefficients`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.recursiveMinorTheorem`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.renamed_product_witness`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.unbalanced_block_minor`
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors](BlockMinors.md)
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors](GenericMinors.md)
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/OrderedSubsets](OrderedSubsets.md)
