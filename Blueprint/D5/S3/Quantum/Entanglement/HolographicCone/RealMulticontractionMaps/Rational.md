# Rational

## Abstract

Rational certificates characterize real validity with zero-output consistency.

For rational coefficients, universal validity over real-weighted graphs is equivalent to a rational distributional certificate, provided every zero-weight output admits a boundary-preserving coloring. Comparison of finite minimizing colorings preserves the minimum under the rational-to-real embedding.

**Definition 1.1 (liftSpec).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.liftSpec`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.liftSpec` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A rational specification is regarded as a real specification by embedding each alpha and beta coefficient into the reals. Boundary input and output words are preserved, and nonnegativity follows from the order-preserving embedding.

**Definition 1.2 (liftGraph).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.liftGraph`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.liftGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

A rational capacitated graph is regarded as a real graph by embedding its capacities into the reals. Vertices, edges, endpoint maps and the boundary map are preserved.

**Theorem 1.3 (castD).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.castD`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.castD` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For any color type and two colors, embedding their rational discrete separation into the reals gives their real discrete separation.

**Theorem 1.4 (cast_normalized).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.cast_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.cast_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Embedding every coordinate of a rational function on a finite type into the reals preserves a coordinate sum equal to one.

**Theorem 1.5 (cast_entropy).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.cast_entropy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.cast_entropy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

For any rational graph with injective boundary map and every boundary coloring into a finite nonempty color type, embedding its rational minimum cut cost into the reals gives exactly the minimum cut cost of the embedded graph.

**Theorem 1.6 (rational_hmec_iff).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.rational_hmec_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.rational_hmec_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Let s have rational nonnegative coefficients and satisfy ZeroConsistent s. Its real lift is valid over every finite real-weighted graph with injective boundary if and only if s has a distributional multicontraction certificate with rational law coefficients.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.castD`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.cast_entropy`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.cast_normalized`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.liftGraph`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.liftSpec`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.rational_hmec_iff`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual](Dual.md)
