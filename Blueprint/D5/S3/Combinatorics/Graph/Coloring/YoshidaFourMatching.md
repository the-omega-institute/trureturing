# Matching bounds on thirteen vertices

## Abstract

Edge counts in a thirteen-vertex graph force matchings of sizes one through four.

**Theorem 1.1 (Matchings from edge counts).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.matching_of_edge_count_thirteen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.matching_of_edge_count_thirteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H be a simple graph on thirteen vertices and let k be between one and four, inclusive. If H has more than (k − 1) · 13 − binom(k, 2) edges, it contains k disjoint edges.

Without such a matching, choose a maximum matching of size m at most k − 1. The tight Tutte deletion set of size s leaves s + 13 − 2m odd components, so there are at least s + 15 − 2k components in all and s is at most k − 1. Identify one representative per component to a single vertex. Each edge has a nonrepresentative endpoint that identifies its component, so this identification is injective on edges. The edges outside the deletion set thus number at most binom(2k − 1 − 2s, 2). At most 78 − binom(13 − s, 2) edges meet the set. Maximizing the sum for the allowed deletion sizes gives 0, 12, 23, and 33 for k equal to 1, 2, 3, and 4.

**Theorem 1.2 (Four disjoint edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.fourMatching_of_edge_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.fourMatching_of_edge_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every simple graph on thirteen vertices with at least thirty-four edges contains a four-edge matching.

At size four, the upper edge bound for an avoiding graph is thirty-three.

**Theorem 1.3 (Matchings after edge deletion).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.matching_after_deletions_thirteen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.matching_after_deletions_thirteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a two-coloring on thirteen vertices, fix k between one and four, inclusive. If the number of deleted edges plus twice ((k − 1) · 13 − binom(k, 2)) is less than 78, some color contains a k-edge matching among the available edges.

The two available colors and the deletion graph cover the 78 host edges. At least one color exceeds the one-color edge bound.

**Theorem 1.4 (Four disjoint edges after eleven deletions).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.fourMatching_after_eleven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.fourMatching_after_eleven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Deleting at most eleven edges of a two-coloring on thirteen vertices leaves a monochromatic four-edge matching.

At least 67 edges remain, giving at least 34 in one color.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.fourMatching_after_eleven`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.fourMatching_of_edge_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.matching_after_deletions_thirteen`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching.matching_of_edge_count_thirteen`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure](WellHuedTutteExposure.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness](YoshidaMatchingRobustness.md)
