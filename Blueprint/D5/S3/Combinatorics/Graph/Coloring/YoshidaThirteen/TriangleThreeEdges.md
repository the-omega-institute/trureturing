# Ramsey numbers of the triangle and three disjoint edges

## Abstract

The triangle and three disjoint edges have ordinary and target Ramsey numbers thirteen.

**Theorem 1.1 (Exact forcing orders).**

$$\operatorname{R}\left(G\right) = 13 \land \operatorname{TR}\left(G\right) = 13$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges.census_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the disjoint union of a triangle and three edges, with census label ``H`?G?CB``. The certificate uses ``H?`@?aG``. Lean checks the vertex permutation between these labels. The ordinary threshold requires a monochromatic copy, and the target threshold requires a Ramsey chain ending in a copy of G.

On thirteen vertices, the first eight vertices reduce to 6,178 catalog representatives up to relabeling and color exchange. The certificate checks all five successive vertex attachments. Each accepted row specifies six nested monochromatic links with pairwise disjoint edge sets. Earlier witnesses lift along the remaining vertex inclusions.

On twelve vertices the red graph `K~~~~{??????` is an eight-vertex clique with four isolated vertices. The two-class capacity check excludes an ordinary monochromatic copy of G in either color. Restriction gives ordinary avoidance at every smaller order.

The checked certificate and census scope are recorded in issue #43919. https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7676619585

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges.census_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen](../YoshidaThirteen.md)
