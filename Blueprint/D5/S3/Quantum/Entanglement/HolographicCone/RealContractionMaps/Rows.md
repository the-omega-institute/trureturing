# Rows

## Abstract

Signed affine rows and boundary consistency.

Signed affine inequalities encode contraction bounds on the disjoint union of input labels and terminal labels.

**Definition 1.1 (Node).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Node`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Node` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The split-graph vertex type is the disjoint union of all Boolean input labels and the finite party type.

**Definition 1.2 (Edge).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Edge`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Edge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A split-graph edge is an ordered pair of split-graph vertices.

**Definition 1.3 (Vars).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Vars`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Vars` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A variable vector assigns an output scalar to every pair of an input label and a right coordinate.

**Definition 1.4 (label).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.label`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.label` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

On input vertices the left label is the vertex itself; on terminal vertices it is that party's left occurrence vector.

**Definition 1.5 (pot).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.pot`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.pot` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A variable vector extends to all split-graph vertices by retaining its values on input vertices and imposing the prescribed right zero-one labels on terminals.

**Definition 1.6 (lengthE).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.lengthE`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.lengthE` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The length of a split-graph edge is the left-coefficient weighted distance between its two left labels.

**Definition 1.7 (signK).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.signK`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.signK` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The scalar sign attached to a Boolean is one for true and negative one for false.

**Definition 1.8 (grad).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.grad`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.grad` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The oriented gradient of a potential on an ordered edge is its value at the first endpoint minus its value at the second.

**Definition 1.9 (row).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.row`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.row` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Each affine row is the signed, right-coefficient weighted output gradient sum on one edge minus that edge's input length.

**Theorem 1.10 (row_affine).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.row_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.row_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Every signed edge row satisfies the affine scaling identity: its value at f plus t times g equals its value at f plus t times the difference between its values at g and zero.

**Definition 1.11 (ZeroConsistent).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.ZeroConsistent`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.ZeroConsistent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Whenever two parties have identical left occurrence labels, they agree in every right coordinate whose coefficient is zero.

**Theorem 1.12 (rows_contract).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.rows_contract`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.rows_contract` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

If all signed affine rows are nonpositive at a variable vector, its extended output potentials satisfy the weighted contraction bound on every split-graph edge.

**Theorem 1.13 (rows_to_rcm).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.rows_to_rcm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.rows_to_rcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A variable vector satisfying every affine row, together with zero-weight boundary consistency, gives a box real contraction map.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Edge`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Node`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Vars`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.ZeroConsistent`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.grad`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.label`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.lengthE`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.pot`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.row`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.row_affine`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.rows_contract`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.rows_to_rcm`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.signK`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic](Basic.md)
