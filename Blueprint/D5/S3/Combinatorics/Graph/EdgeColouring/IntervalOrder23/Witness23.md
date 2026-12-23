# A span-38 coloring at order 23

## Abstract

A checked list of 232 colored edges attains span 38 on 23 vertices.

**Definition 1.1 (The concrete edge list).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.edges`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.edges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The list supplies 232 ordered endpoint pairs and their colors.

**Definition 1.2 (The vertex spectrum starts).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.lowerEndpoint`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.lowerEndpoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The start list is indexed by vertex labels 0 through 22.

**Theorem 1.3 (Acceptance of the attaining list).**

$$\mathrm{certificateAccepted}\left(23, 38, 232, edges, lowerEndpoint\right) = true$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.certificateAccepted_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The shared checker returns true on the given edges and starts for order 23, span 38 and count 232.

**Definition 1.4 (The attaining coloring).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.witness38`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.witness38` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Soundness and the typed builder give a coloring on Fin 23 using all 38 colors. The builder’s subtype certifies that its edge set has cardinality 232.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.certificateAccepted_edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.lowerEndpoint`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.witness38`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate](../IntervalColoring/WitnessCertificate.md)
