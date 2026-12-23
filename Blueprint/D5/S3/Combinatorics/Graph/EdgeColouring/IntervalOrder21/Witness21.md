# A span-34 coloring at order 21

## Abstract

Attaching a four-clique along a color-1 edge increases order by two and span by three.

**Definition 1.1 (Four-clique attachment).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.prependK4`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.prependK4` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Given a Coloring n span and an existing ordered edge (u,v) of color 1, the construction returns a Coloring (n+2) (span+3). Old edges embed into the first n vertices and their colors increase by three. Five fixed rows represent the added edges on u, v and two fresh vertices. Their colors are 1, 2, 2, 3 and 3. The old attachment vertices gain colors 2 and 3, the fresh vertices have colors 1 through 3, and each other vertex keeps its shifted spectrum, including empty spectra. The proof verifies ordering, palette coverage, properness and exact interval spectra for arbitrary n and span.

**Theorem 1.2 (Attainment at order 21).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.witness34`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.witness34` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The frozen order-19 witness uses all 31 colors. Its coverage property supplies an existing color-1 edge. Four-clique attachment gives a nonempty Coloring 21 34.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.prependK4`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.witness34`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Witness19](../IntervalOrder19/Witness19.md)
