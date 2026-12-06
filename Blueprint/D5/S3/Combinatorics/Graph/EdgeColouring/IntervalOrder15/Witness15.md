# A span-23 coloring at order 15

## Abstract

A checked list of 92 colored edges attains span 23 on 15 vertices.

**Definition 1.1 (The concrete edge list).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.edges`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.edges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The list supplies 92 ordered endpoint pairs and their colors.

**Definition 1.2 (The vertex spectrum starts).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.lowerEndpoint`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.lowerEndpoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The start list is indexed by vertex labels 0 through 14.

**Theorem 1.3 (Acceptance of the attaining list).**

$$\mathrm{certificateAccepted}\left(15, 23, 92, edges, lowerEndpoint\right) = true$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The shared checker returns true on the given edges and starts for order 15, span 23 and count 92.

**Definition 1.4 (The attaining coloring).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.witness23`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.witness23` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Soundness and the typed builder give a coloring on Fin 15 using all 23 colors. The builder’s subtype certifies that its edge set has cardinality 92.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted_edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.lowerEndpoint`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.witness23`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate](../IntervalColoring/WitnessCertificate.md)
