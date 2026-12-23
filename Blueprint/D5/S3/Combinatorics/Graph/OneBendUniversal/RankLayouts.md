# Uniform sites from marked layouts

## Abstract

Assume every strictly straight-line planar graph of every finite labeled order admits a marked integer layout. At a fixed order there are finitely many labeled graphs, so their ranks have a common finite bound after choosing witnesses. Pack each ordering with sufficiently large gaps between vertex ranks to accommodate the marks. The resulting common vertex set has exactly n parabolic sites.

**Definition 1.1 (Marked integer layouts).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.MarkedLayout`

*Formalization.* `D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.MarkedLayout` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

The vertex ranks are injective. Each unordered edge has its own interior rank, distinct from every vertex and every other edge mark. For marks d less than w and corresponding endpoints a at most b and A at most B, require A at most a or d less than A, and B at most b or b less than w.

**Theorem 1.2 (Geometric realization of integer layouts).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.marked_layout_draws`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.marked_layout_draws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

Replace every rank i by the negative real number minus (1/32) to the power i. The strict ordering and factor-sixteen separation yield the geometric hypotheses, so the parabolic vertex sites and associated bend points realize a valid one-bend drawing.

**Theorem 1.3 (Uniform sites from marked layouts).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.universal_of_integer_layouts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.universal_of_integer_layouts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hazel Everett, Sylvain Lazard, Giuseppe Liotta, Stephen Wismath (2010). *Small Universal Point Sets for Planar Graphs*. DOI: [10.1007/s00454-009-9149-3](https://doi.org/10.1007/s00454-009-9149-3). URL: <https://doi.org/10.1007/s00454-009-9149-3>.

*Commentary.*

Assume every strictly straight-line planar graph of every finite labeled order admits a marked integer layout. At a fixed order there are finitely many labeled graphs, so their ranks have a common finite bound after choosing witnesses. Pack each ordering with sufficiently large gaps between vertex ranks to accommodate the marks. The resulting common vertex set has exactly n parabolic sites.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.MarkedLayout`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.marked_layout_draws`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.universal_of_integer_layouts`
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/Geometry](Geometry.md)
