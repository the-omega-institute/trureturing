# Duality

## Abstract

Counterexample graphs and exact real contraction criteria.

Affine separation supplies capacity-bounded conserved currents, a counterexample graph, and exact real contraction criteria over arbitrary linearly ordered fields, with zero-weight boundary consistency explicit.

**Theorem 1.1 (farkas_dual_counterexample_graph).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality.farkas_dual_counterexample_graph`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality.farkas_dual_counterexample_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Assume zero-weight boundary consistency and nonexistence of a box real contraction map. There is a finite graph on the disjoint union of input labels and terminal labels, with the terminal inclusion as injective boundary map, together with conserved output currents bounded by the corresponding coefficient times edge capacity. Its left entropy sum is at most the input-length budget; that budget is strictly less than the total boundary flux, which is at most its right entropy sum.

**Theorem 1.2 (hei_valid_iff_exists_rcm).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality.hei_valid_iff_exists_rcm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality.hei_valid_iff_exists_rcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For every specification satisfying zero-weight boundary consistency, validity over finite graphs is equivalent to existence of a box real contraction map.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality.farkas_dual_counterexample_graph`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality.hei_valid_iff_exists_rcm`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea](Coarea.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Farkas](Farkas.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow](Flow.md)
