# Hahn series embedding and residue over the original field

## Abstract

Hahn series embedding and residue over the original field.

**Definition 1.1 (Embedding finitely supported exponents).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.toHahn`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.toHahn` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Map each group algebra monomial to the corresponding Hahn monomial with the same coefficient.

**Theorem 1.2 (Coefficient preservation).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.coeff_toHahn`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.coeff_toHahn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The coefficient of each exponent is preserved by the Hahn embedding.

**Theorem 1.3 (Order of a nonzero leading coefficient).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.orderTop_toHahn`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.orderTop_toHahn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

If coefficients below an exponent vanish and the coefficient at that exponent is nonzero, the order of the Hahn image is exactly that exponent.

**Definition 1.4 (Multiplicative valuation).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.v`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.v` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

The multiplicative valuation is the order with reversed ordering, including zero at infinite order.

**Theorem 1.5 (Reversed order comparison).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.v_le_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.v_le_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Comparing multiplicative valuations is equivalent to comparing Hahn orders in the reverse direction.

**Definition 1.6 (Constant coefficient in the valuation subring).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.residue`

*Formalization.* `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.residue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

Sending an integral Hahn series to its coefficient at zero defines a homomorphism to the original field. Only pairs of zero exponents contribute to the constant term of a product of integral series.

**Theorem 1.7 (Kernel of the residue map).**

Lean statement: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.residue_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.residue_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Grinberg, Darij and Liber, Benjamin (2026). *Positive Greedoids from Concave Phylogenetic Functions*. DOI: [10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365). URL: <https://arxiv.org/abs/2612.02365v1>.

*Commentary.*

An integral Hahn series has zero residue exactly when its multiplicative valuation is strictly below one.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.coeff_toHahn`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.orderTop_toHahn`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.residue`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.residue_eq_zero_iff`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.toHahn`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.v`
- Truth anchor: `D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue.v_le_iff`
