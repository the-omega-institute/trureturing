# The clique-restricted maximum span at multiples of three

## Abstract

The exact maximum interval edge-coloring span of K₇-free simple graphs on 3g vertices for every g ≥ 1.

Coloring n w labels exactly n vertices by Fin n and stores edges as increasing endpoint pairs. Every color from 1 to w occurs, and the distinct incident colors at each nonisolated vertex form a consecutive interval. Isolates count toward the order and have empty palettes. The graph may be disconnected. The underlying simple graph forgets the ordering of each pair. CliqueFree 7 excludes seven pairwise adjacent vertices.

**Theorem 1.1 (The greatest attainable span at order 3g).**

$$\forall g \in Nat,\; 1 \le g \Rightarrow \mathrm{IsGreatest}\left(\{w: Nat \mid \exists G \in \mathrm{Coloring}\left(3 \cdot g, w\right),\; \mathrm{CliqueFree}\left(\mathrm{toSimpleGraph}\left(G\right), 7\right)\}, 5 \cdot g - 3\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree.isGreatest_cliqueFree_seven_of_three_mul` (`✓ std3`). ∎

*Resolves.* `Problems/lin-2026-interval-edge-coloring-clique-free-six-order-three` (proved) by `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree.isGreatest_cliqueFree_seven_of_three_mul`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-interval-edge-coloring-clique-free-six-order-three","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree.isGreatest_cliqueFree_seven_of_three_mul","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

IsGreatest asserts attainment at 5g − 3 and an upper bound on every attainable natural span. The carrier allows the edge-empty coloring at span zero. Since 5g − 3 ≥ 2, the maximum equals Lin’s M₆(3g) over graphs with at least one edge.

At an even event cut x with 2b active vertices, counting matching edges inside the active set bounds the sum T of triangular weights by the induced edge count. Turán’s bound for six parts and integrality give T ≤ ⌊5b²/3⌋. Rounding raises the lower bound on the normalized potential’s second difference by 4n when b is nonzero modulo three. For n = 3g compare against nx(n − x) plus 4n at the nonmultiples of three. The second difference of this correction is at most 4n at steps nonzero modulo three and is zero at other steps. At an empty cut a unit step has zero triangular weight. Both potentials vanish at the boundaries, so the discrete minimum principle gives the comparison at x = 1 and x = n − 1. The endpoint identity then gives 3w + 9 ≤ 5n.

The two-edge path attains span two at g = 1. For g ≥ 2, a three-color initial block, g − 2 translated five-color blocks, and a four-color terminal block give 3g vertices and 5g − 3 colors. The block rows assign each edge a unique color, use every color, and give consecutive palettes at the shared vertices. Each row is a matching of at most three edges. The palettes of clique vertices intersect pairwise because each edge supplies a shared color. Their latest start belongs to every palette, so a seven-clique would require seven vertices incident with that color. A row meets at most six vertices.

Lin’s Theorem 10.2 gives the upper bound at every order 3g and gives equality for even g, when 3g is even and six divides twice the order. Together, the two-edge path and the block schedule attain the bound for every g ≥ 1 and supply the odd-g family asked for in §11.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree.isGreatest_cliqueFree_seven_of_three_mul`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd](CliqueFreeFourOdd.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts](EventCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential](Potential.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate](WitnessCertificate.md)
