# Flow

## Abstract

Capacity-bounded conserved currents from row multipliers.

Nonnegative signed-row multipliers give the capacity bound. Constancy of total flux and the Kirchhoff conservation law additionally require the separating strict-positivity premise: the weighted affine-row sum is strictly positive at every variable vector f. Nonnegativity of the multipliers alone does not imply conservation.

**Definition 1.1 (Mult).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.Mult`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.Mult` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A multiplier family assigns a scalar to each pair consisting of a split-graph ordered edge and a right-output Boolean sign vector.

**Definition 1.2 (capacity).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.capacity`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.capacity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The capacity attached to an edge is the sum of all sign-row multipliers on that edge.

**Definition 1.3 (current).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.current`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.current` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For output coordinate j, the current on an edge is the multiplier-weighted signed sum of its right coefficient.

**Definition 1.4 (flux).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.flux`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.flux` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The flux of an ordered-edge current against a vertex potential is the sum of current times oriented potential difference.

**Definition 1.5 (total).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.total`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.total` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The total flux sums, over right coordinates, the flux of each induced current against its extended output potential.

**Definition 1.6 (budget).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.budget`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.budget` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The input-length budget is the sum over split-graph edges of multiplier capacity times weighted input-label distance.

**Theorem 1.7 (dual_identity).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.dual_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.dual_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For every variable potential, the multiplier-weighted sum of affine rows equals total output flux minus the input-length budget.

**Theorem 1.8 (capacity_bound).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.capacity_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.capacity_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Nonnegative row multipliers make the absolute current in each right coordinate at most its coefficient times the induced edge capacity.

**Theorem 1.9 (constant_total).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.constant_total`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.constant_total` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

If the multiplier-weighted affine row sum is strictly positive at every variable vector, total output flux is independent of that vector and equals its value at zero.

**Definition 1.10 (Conserved).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.Conserved`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.Conserved` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A current is conserved when its flux is zero against every potential vanishing at all terminal vertices.

**Theorem 1.11 (kirchhoff).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.kirchhoff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.kirchhoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

If the multiplier-weighted affine row sum is strictly positive at every variable vector, each right-coordinate current is conserved in the stated weak Kirchhoff sense.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.Conserved`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.Mult`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.budget`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.capacity`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.capacity_bound`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.constant_total`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.current`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.dual_identity`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.flux`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.kirchhoff`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.total`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows](Rows.md)
