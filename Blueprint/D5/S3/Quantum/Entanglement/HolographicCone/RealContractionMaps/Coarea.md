# Coarea

## Abstract

Finite coarea and real contraction soundness.

Finite threshold cuts bound total variation and establish soundness of real contraction maps over arbitrary linearly ordered fields, extending the real-scalar contraction framework.

**Theorem 1.1 (threshold_gap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.threshold_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.threshold_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Suppose a finite set contains every value of a potential below a positive threshold a. There is a nonnegative predecessor b below a such that every potential value is at most b or at least a. If b is positive it belongs to the finite set, and every potential value below b belongs to that set with b removed.

**Theorem 1.2 (layer).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.layer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.layer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Let b be at most a in a linearly ordered field, and suppose each of x and y is at most b or at least a. Raising the truncation level from b to a changes the absolute difference by the gap width a minus b multiplied by the absolute difference of the threshold bits at a. This also holds when the gap width is zero.

**Theorem 1.3 (finite_coarea_cut_ge_minCut).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.finite_coarea_cut_ge_minCut`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.finite_coarea_cut_ge_minCut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For every finite nonnegative-capacity graph and party subset, a vertex potential in the interval from zero to one with the prescribed zero-one boundary data has total variation at least the cut entropy.

**Theorem 1.4 (exchange).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For finite vertex and coordinate types, the weighted sum of coordinate total variations equals the sum over ordered edges of capacity times weighted coordinate distance.

**Theorem 1.5 (rcm_soundness).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.rcm_soundness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.rcm_soundness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For any real contraction map and finite nonnegative-capacity graph, feasibility of every left boundary cut implies feasibility of every right boundary cut and the stated graph inequality.

**Theorem 1.6 (rcm_valid).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.rcm_valid`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.rcm_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Every specification admitting a real contraction map is valid on all finite nonnegative-capacity graphs with injective boundary maps.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.exchange`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.finite_coarea_cut_ge_minCut`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.layer`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.rcm_soundness`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.rcm_valid`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.threshold_gap`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic](Basic.md)
