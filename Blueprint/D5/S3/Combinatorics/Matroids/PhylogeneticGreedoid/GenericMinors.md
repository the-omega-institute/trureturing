# Independent matrix variables preserve a unit leading coefficient and multiaffinity

## Abstract

Independent matrix variables preserve a unit leading coefficient and multiaffinity.

**Theorem 1.1 (Matching monomial isolates a term).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_weighted_genericMinors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_weighted_genericMinors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

A matching monomial in a weighted sum with distinct column sets extracts the signed coefficient of its own determinant term and weight. The identity permutation has sign one in every characteristic.

**Theorem 1.2 (Coefficients of separated variables).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_sumRingEquiv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_sumRingEquiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Successive coefficient extraction in the two variable families equals the coefficient at the combined monomial.

**Theorem 1.3 (Coefficient of the combined monomial).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_flatWeightedGenericMinors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_flatWeightedGenericMinors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

A monomial specifying the parent matching and a weight monomial has coefficient equal to the signed weight coefficient.

**Theorem 1.4 (Multiaffinity of the mixed polynomial).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.degreeOf_flatWeightedGenericMinors_le_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.degreeOf_flatWeightedGenericMinors_le_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Parent matching monomials use each variable at most once and the weights are multiaffine in disjoint descendant variables, so the degree in any variable is at most one.

**Theorem 1.5 (Exponent extraction through mixing).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_gradedGenericSum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_gradedGenericSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Extracting a group exponent of a sum of generic minors times descendant series gives the corresponding weighted polynomial sum.

**Theorem 1.6 (A unit coefficient survives mixing).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.gradedGenericSum_leading`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.gradedGenericSum_leading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

If the terms have a common lower exponent bound and one weight at that bound has a monomial of coefficient one, the mixed sum inherits vanishing below the bound, a unit coefficient and multiaffinity at the bound.

**Theorem 1.7 (Composition of variable renamings).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.gradedRename_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.gradedRename_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Renaming variables twice in the group algebra agrees with renaming by the composite.

**Theorem 1.8 (Injective renaming preserves the leading property).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.gradedRename_leading`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.gradedRename_leading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

An injective variable renaming preserves a lower exponent bound, the existence of a unit coefficient and the individual variable degree bounds.

**Theorem 1.9 (Generic parent multiplication).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.genericMatrix_mul_minor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.genericMatrix_mul_minor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The determinant after multiplying by a fresh generic matrix expands into the graded weighted sum with intermediate ordered column sets, then embeds the parent row variables into the full variable family.

**Theorem 1.10 (Leading coefficients after generic multiplication).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.genericMatrix_mul_leading`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.genericMatrix_mul_leading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

A common lower bound, multiaffine coefficients and an attained unit coefficient in the inner minors give the corresponding strengthened property for the mixed minor.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_flatWeightedGenericMinors`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_gradedGenericSum`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_sumRingEquiv`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.coeff_weighted_genericMinors`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.degreeOf_flatWeightedGenericMinors_le_one`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.genericMatrix_mul_leading`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.genericMatrix_mul_minor`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.gradedGenericSum_leading`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.gradedRename_comp`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors.gradedRename_leading`
- Dependency: [D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors](BlockMinors.md)
