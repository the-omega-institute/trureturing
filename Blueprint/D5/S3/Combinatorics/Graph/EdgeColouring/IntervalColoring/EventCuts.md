# Even event cuts and triangular profiles

## Abstract

Entry and exit events of the vertex spectra give a cut profile of the same order and span.

**Theorem 1.1 (A cut profile for every interval coloring).**

$$\forall n \in Nat,\; \forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(n, s\right),\; \exists coord \in \mathrm{Fin}\left(s\right) \to Nat,\; \mathrm{IsCutProfile}\left(n, coord\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_cut_profile` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Rank two events per vertex by time and then by vertex and event kind. Empty spectra have entry and exit times span + 1 and span + 2. Every color prefix includes all events at that time. Its length is even because the active vertices are matching endpoints. Between two even cuts, every changed vertex uses a distinct intervening event. This gives the symmetric-difference bound for the matching capacity inequality. The zero-active cut has no color coordinate.

**Definition 1.2 (Refined widths and windows).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.RefinedCutProfile`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.RefinedCutProfile` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The predicate specifies coordinate bounds, zero-width exclusions, triangular capacities, adjacent width bounds and upper bounds on the number of colors in overlapping windows. The extraction theorem chooses the actual half-cardinalities of the even event cuts.

**Theorem 1.3 (The overlapping-window inequality).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_refined_cut_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_refined_cut_profile` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The entered set at x has cardinality x+b(x) and the exited set at y has cardinality y−b(y). For 1 ≤ x ≤ y < n with y−x < b(x)+b(y), strict overlap yields a vertex in their difference. For each color in the window the vertex has an incident edge. Ordered simple pairs inject these colors into distinct neighbors in the entered set at y minus the exited set at x, excluding the vertex itself. This set of possible neighbors has cardinality y−x+b(x)+b(y)−1 and at most n−1 elements, giving the Lean bound min(n−1, y−x+b(x)+b(y)−1) on the number of colors with coordinates in [x,y]. Lin’s Theorem 11.1 gives min(Δ(G), y−x+b(x)+b(y)−1), where Δ(G) is the maximum degree. The Lean bound is its order-only consequence since Δ(G) ≤ n−1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.RefinedCutProfile`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_cut_profile`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_refined_cut_profile`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring](Coloring.md)
