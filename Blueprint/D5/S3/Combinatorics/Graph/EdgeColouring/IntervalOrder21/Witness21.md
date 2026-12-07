# A span-34 coloring at order 21

## Abstract

A checked list of 157 colored edges attains span 34 on 21 vertices.

**Definition 1.1 (The concrete edge list).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.edges`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.edges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The order-19 list has all colors increased by three. The five added edges complete a four-clique on vertices 0, 1, 19 and 20 whose shared edge has color 4.

**Definition 1.2 (The vertex spectrum starts).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.lowerEndpoint`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.lowerEndpoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The start list is indexed by vertex labels 0 through 20.

**Theorem 1.3 (Acceptance of the attaining list).**

$$\mathrm{certificateAccepted}\left(21, 34, 157, edges, lowerEndpoint\right) = true$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.certificateAccepted_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The shared checker returns true on the given edges and starts for order 21, span 34 and count 157.

**Definition 1.4 (The attaining coloring).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.witness34`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.witness34` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Soundness and the typed builder give a coloring on Fin 21 using all 34 colors. The builder’s subtype certifies that its edge set has cardinality 157.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.certificateAccepted_edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.lowerEndpoint`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.witness34`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Witness19](../IntervalOrder19/Witness19.md)
