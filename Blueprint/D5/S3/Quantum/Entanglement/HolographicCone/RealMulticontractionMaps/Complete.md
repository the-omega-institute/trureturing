# Complete

## Abstract

Finite deterministic separations and the real simplex obstruction.

The rational nine-vertex simplex obstruction transfers to a real simplex certificate whose proposed inequality fails. Rational.castD preserves discrete separations, and Rational.cast_normalized preserves probability sums under the rational-to-real embedding. The transfer also preserves nonnegativity, boundary values and total-variation distances. Binary and ternary deterministic separations follow from Examples.deterministic_incomplete. These statements concern finite graph multiway-cut entropies.

**Theorem 1.1 (real_obstruction).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The real lift of the rational specification badSpec is not valid on all finite real-weighted graphs with injective boundary maps.

**Theorem 1.2 (real_simplex_unsound).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_simplex_unsound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_simplex_unsound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Embedding the rational witness coordinates into the reals gives a simplex multicontraction certificate for the real lift of badSpec, even though that real specification is not universally valid.

**Definition 1.3 (SimplexMulticontractionSoundTernaryReal).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.SimplexMulticontractionSoundTernaryReal`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.SimplexMulticontractionSoundTernaryReal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The universal closed claim asserts that ternary simplex multicontraction certificates imply validity for all real-weighted specifications with arbitrary finite boundary, input and output index types.

**Theorem 1.4 (real_simplex_refutation).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_simplex_refutation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_simplex_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

The real lift of badSpec disproves SimplexMulticontractionSoundTernaryReal: a real ternary simplex certificate exists, yet the associated inequality fails on the nine-vertex graph.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.SimplexMulticontractionSoundTernaryReal`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_obstruction`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_simplex_refutation`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_simplex_unsound`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box](Box.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples](Examples.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Obstruction](Obstruction.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational](Rational.md)
