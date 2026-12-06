# Even event cuts and triangular profiles

## Abstract

Entry and exit events of the vertex spectra give a cut profile of the same order and span.

**Theorem 1.1 (A cut profile for every interval coloring).**

$$\forall n \in Nat,\; \forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(n, s\right),\; \exists coord \in \mathrm{Fin}\left(s\right) \to Nat,\; \mathrm{IsCutProfile}\left(n, coord\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_cut_profile` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Rank two events per vertex by time and then by vertex and event kind. Empty spectra have entry and exit times span + 1 and span + 2. Every color prefix includes all events at that time. Its length is even because the active vertices are matching endpoints. Between two even cuts, every changed vertex uses a distinct intervening event. This gives the symmetric-difference bound for the matching capacity inequality. The zero-active cut has no color coordinate.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_cut_profile`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring](Coloring.md)
