# Ramsey numbers of the graph `F??Fw`

## Abstract

The six-edge census graph `F??Fw` has ordinary and target Ramsey numbers eleven.

**Theorem 1.1 (Exact forcing orders for `F??Fw`).**

$$\operatorname{R}\left(G\right) = 11 \land \operatorname{TR}\left(G\right) = 11$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SevenVertices/Target35.exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

A red-blue coloring of the complete graph on eleven vertices has a vertex of degree at least six in one color. Choose a six-edge monochromatic star at such a vertex. After each choice, exclude its center from subsequent copies and choose the next smaller monochromatic star in the remaining vertices.

On ten vertices, color two disjoint five-vertex cliques red and color the cut blue. Each vertex has at most five neighbors of either color. Restricting this coloring to smaller hosts still excludes a monochromatic six-edge star.

Certificate source https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7675877772

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SevenVertices/Target35.exact`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus](../../../YoshidaTargetCensus.md)
