# Finite

## Abstract

Hamming distances and unit-weight certificates.

Column subsets and Hamming distance express unit-weight contraction certificates for arbitrary finite occurrence matrices.

**Definition 1.1 (countD).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.countD`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.countD` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The Hamming distance countD counts the coordinates where two Boolean labels differ.

**Theorem 1.2 (unit_dist).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.unit_dist`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.unit_dist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For every pair of Boolean labels, their unit-weight absolute-difference distance over K is the scalar cast of their Hamming distance.

**Definition 1.3 (setsOf).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.setsOf`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.setsOf` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The family setsOf x consists of the column subsets of the Boolean row matrix x.

**Theorem 1.4 (occ_sets).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.occ_sets`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.occ_sets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The occurrence vector of party a in the column subsets setsOf x is exactly the original row x(a).

**Definition 1.5 (units).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.units`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.units` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The specification units K x y uses the column subsets of x and y and assigns coefficient one to every left and right coordinate.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.countD`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.occ_sets`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.setsOf`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.unit_dist`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.units`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic](Basic.md)
