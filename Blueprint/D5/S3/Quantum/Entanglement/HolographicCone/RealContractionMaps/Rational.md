# Rational

## Abstract

Exact rational certificates for real-valid inequalities.

Rational graph entropies agree with their real casts. Under the ZeroConsistent compatibility premise, Complete.rational_hei_valid_iff_exists_rational_rcm uses these identities to equate real validity of rational coefficients with an exact rational box certificate.

**Definition 1.1 (realSpec).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.realSpec`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.realSpec` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A rational specification gives a real specification by casting its coefficients and preserving its two subset families.

**Definition 1.2 (realGraph).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.realGraph`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.realGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A rational graph gives a real graph by casting every capacity and preserving its boundary map.

**Theorem 1.3 (cast_entropy).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.cast_entropy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.cast_entropy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For any finite rational-capacity graph with injective boundary map, the real cast of each rational cut entropy equals the cut entropy of its real-capacity graph.

**Theorem 1.4 (cast_bit).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.cast_bit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.cast_bit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The rational-to-real embedding preserves each Boolean zero-one value. This identity is used both in graph entropy transport and in the rational completeness proof in Complete.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.cast_bit`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.cast_entropy`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.realGraph`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.realSpec`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality](Duality.md)
