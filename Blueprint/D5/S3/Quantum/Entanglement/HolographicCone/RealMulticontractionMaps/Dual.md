# Dual

## Abstract

Distributional completeness and explicit Farkas-dual counterexample graphs.

Fourier-Motzkin separation supplies nonnegative edge weights when the probability and contraction constraints are infeasible. A graph on boundary parties and input words joins each party to its input word. Sufficient pendant capacities force minimizing positive-weight output cuts to respect the prescribed boundary values. The resulting graph separates universal validity from infeasible distributional certificates. Completeness assumes zero-output consistency; strictly positive output coefficients suffice.

**Theorem 1.1 (A separating law yields an explicit counterexample topology).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual.farkas_counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual.farkas_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Assume ZeroConsistent s and that no distributional multicontraction certificate exists. Then there are nonnegative weights w on ordered input-word pairs such that dualGraph s w has an injective boundary map and violates the specified inequality. This graph has exactly the declared vertex type A plus Cube X and edge type Pair X plus A; its boundary map is Sum.inl, its pair-edge capacities are w, and its common pendant capacity is determined by D and the output coefficients.

**Theorem 1.2 (hmec_valid_iff_exists_distributional_mcm).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual.hmec_valid_iff_exists_distributional_mcm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual.hmec_valid_iff_exists_distributional_mcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For any linearly ordered field, finite index and party types, and finite nonempty input and output color types, assume ZeroConsistent s. Then validity on every finite graph with injective boundary is equivalent to existence of a distributional multicontraction certificate.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual.farkas_counterexample`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual.hmec_valid_iff_exists_distributional_mcm`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas](Farkas.md)
