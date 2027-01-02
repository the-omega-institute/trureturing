# Farkas

## Abstract

Affine probability constraints and explicit dual graph capacities.

**Theorem 1.1 (dual_budget_nonneg).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.dual_budget_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.dual_budget_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A nonnegative weighted sum of input-pair distances is nonnegative. This is the distance budget of the dual graph.

The affine system has one row for each input pair, each nonnegativity constraint, and each of the two normalization inequalities for every output. Zero-output consistency requires a boundary-preserving coloring whenever the corresponding output coefficient is zero. Positive output coefficients do not require this separate assumption.

**Definition 1.2 (Pair).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Pair`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Pair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Pair X is the ordered-pair type of input words, indexing the pairwise contraction constraints.

**Definition 1.3 (Col).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Col`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Col` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Col s is the dependent sum of Part s j over output indices j. A coefficient vector on Col s contains all output-law coefficients.

**Definition 1.4 (Row).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Row`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Row` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Row s indexes all affine inequalities: input-word pairs, nonnegativity constraints for individual coefficients, and the two opposite normalization inequalities for each output.

**Definition 1.5 (unpack).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.unpack`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.unpack` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A coefficient vector on Col s is converted into its family of output laws by evaluating the vector at the dependent pair consisting of j and its boundary-preserving coloring p.

**Definition 1.6 (row).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.row`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.row` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For an input pair, row is beta-weighted expected output separation minus input distance. For a coefficient it is its negative. The two normalization rows are total mass minus one and one minus total mass. Requiring every row to be nonpositive is exactly the certificate feasibility system.

**Theorem 1.7 (row_affine).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.row_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.row_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Each row of the certificate system is affine: its value at f plus t times g equals its value at f plus t times the difference between its values at g and at zero. This holds for every row index and all coefficient vectors f and g and scalars t.

**Definition 1.8 (ZeroConsistent).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.ZeroConsistent`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.ZeroConsistent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Zero-output consistency requires Part s j to be nonempty whenever beta j equals zero. Thus even an output term absent from the weighted inequality has at least one boundary-preserving whole coloring available for a normalized law.

**Definition 1.9 (The graph determined by a nonnegative separator).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.dualGraph`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.dualGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For nonnegative weights w on ordered input-word pairs, dualGraph has vertex type A plus Cube X and edge type Pair X plus A. Its boundary map is Sum.inl. Each input pair joins its two word vertices with capacity w. Each boundary party is joined to its prescribed input word by a pendant edge of common capacity M, where D is the sum of w times input distance and M is the sum over output indices j of (D+1) divided by beta j. These capacities are nonnegative, including when an output coefficient is zero.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Col`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Pair`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Row`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.ZeroConsistent`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.dualGraph`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.dual_budget_nonneg`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.row`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.row_affine`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.unpack`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model](Model.md)
