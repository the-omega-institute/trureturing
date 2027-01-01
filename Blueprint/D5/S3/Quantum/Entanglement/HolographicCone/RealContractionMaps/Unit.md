# Unit

## Abstract

Unit-weight Boolean separation with distinct subsystem columns.

Unit-weight inequalities can have real contraction maps without Boolean contraction maps. The balanced eleven-party example uses twelve left terms and eight right terms, with all twenty subsystem columns distinct and noncomplementary.

**Definition 1.1 (dx).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dx`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dx` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The twelve rows of dx are the prescribed twelve-coordinate left occurrence labels. Row zero is the purifier label; the remaining rows describe eleven parties.

**Definition 1.2 (dy).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dy`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The twelve rows of dy are the prescribed eight-coordinate right occurrence labels for the same purifier and eleven parties.

**Definition 1.3 (core).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.core`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.core` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The six inputs are indexed by the edges of a tetrahedron. Each of the four output bits is the conjunction of the three inputs incident at the corresponding vertex.

**Definition 1.4 (lowerBlock).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.lowerBlock`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.lowerBlock` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The lower eight-coordinate natural-valued block records the four core bits and allocates the remaining value of twice the input Hamming weight minus the core weight into four consecutive slots, each of capacity two.

**Definition 1.5 (upperBlock).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.upperBlock`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.upperBlock` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The upper eight-coordinate natural-valued block records the complements of the core bits of the complemented input, followed by four zeros.

**Definition 1.6 (firstSix).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.firstSix`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.firstSix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The function firstSix restricts a twelve-coordinate Boolean label to its first six coordinates.

**Definition 1.7 (lastSix).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.lastSix`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.lastSix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The function lastSix restricts a twelve-coordinate Boolean label to its last six coordinates.

**Definition 1.8 (twiceMap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.twiceMap`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.twiceMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The natural-valued doubled output is the coordinatewise sum of the lower block of the first six bits and the upper block of the last six bits.

**Definition 1.9 (distinctMap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinctMap`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinctMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The real-valued output map casts twiceMap into K and divides every coordinate by two.

**Theorem 1.10 (distinct_certificate).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinct_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinct_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The map distinctMap is a real contraction map for the unit-weight specification with left labels dx and right labels dy, over every linearly ordered field.

**Definition 1.11 (dcol).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dcol`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dcol` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The twenty-coordinate column family concatenates the twelve left occurrence coordinates and the eight right occurrence coordinates of each party.

**Theorem 1.12 (distinct_columns).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinct_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinct_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Each party has equal left and right occurrence counts. Every concatenated column is false at the purifier and true at some party. Any two distinct columns differ at some party and agree at some party; thus they are neither identical nor complementary.

**Definition 1.13 (dcenter).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dcenter`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dcenter` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The distinguished twelve-coordinate cube center has true on the first six coordinates and false on the last six.

**Theorem 1.14 (distinct_obstruction).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinct_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinct_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For every eight-coordinate Boolean output, some party's right label is farther from that output than its left label is from dcenter.

**Theorem 1.15 (balanced_distinct_unit_incomplete).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.balanced_distinct_unit_incomplete`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.balanced_distinct_unit_incomplete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The specification with twelve terminal labels including the purifier has unit coefficients and equal left and right occurrence counts at every terminal. Its twenty subsystem columns are nonempty, normalized at the purifier, pairwise distinct and pairwise noncomplementary. It admits a box real contraction map and is valid on finite graphs, but admits no Boolean contraction map. The eleven nonpurifier terminals give the balanced eleven-party separation.

**Definition 1.16 (BooleanContractionCompleteBalancedDistinctUnit).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.BooleanContractionCompleteBalancedDistinctUnit`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.BooleanContractionCompleteBalancedDistinctUnit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The universal closed claim says that every valid rational unit-weight specification with a purifier, balanced terminal counts, and nonempty normalized columns distinct up to complement admits a Boolean contraction map. Party and coordinate counts are arbitrary.

**Theorem 1.17 (balanced_distinct_unit_refutation).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.balanced_distinct_unit_refutation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.balanced_distinct_unit_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The balanced eleven-party counterexample disproves BooleanContractionCompleteBalancedDistinctUnit: its inequality is valid, but it admits no Boolean contraction map.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.BooleanContractionCompleteBalancedDistinctUnit`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.balanced_distinct_unit_incomplete`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.balanced_distinct_unit_refutation`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.core`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dcenter`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dcol`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinctMap`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinct_certificate`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinct_columns`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.distinct_obstruction`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dx`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.dy`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.firstSix`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.lastSix`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.lowerBlock`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.twiceMap`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.upperBlock`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea](Coarea.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite](Finite.md)
