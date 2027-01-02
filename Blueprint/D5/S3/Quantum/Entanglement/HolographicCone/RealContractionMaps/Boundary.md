# Boundary

## Abstract

Boundary consistency at positive output coefficients.

For any specification, validity forces boundary agreement at every output coordinate with a strictly positive coefficient.

**Definition 1.1 (singleEdge).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.singleEdge`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.singleEdge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For parties a and b, singleEdge has the party set itself as vertex set, the identity boundary map, unit capacity on the ordered pair from a to b, and zero capacity elsewhere.

**Theorem 1.2 (edge_entropy).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.edge_entropy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.edge_entropy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The entropy of a party subset in singleEdge is the absolute difference of its membership bits at the two selected parties.

**Theorem 1.3 (positive_boundary).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.positive_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.positive_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

If a specification is valid, parties with identical left occurrence labels have identical membership bits in every right coordinate whose coefficient is strictly positive.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.edge_entropy`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.positive_boundary`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.singleEdge`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea](Coarea.md)
