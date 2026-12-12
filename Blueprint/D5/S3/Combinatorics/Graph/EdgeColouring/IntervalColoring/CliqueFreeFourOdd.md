# The clique-restricted maximum interval edge-coloring span at odd order

## Abstract

The exact maximum span for finite K₅-free simple graphs at every odd order n ≥ 3.

Coloring n w labels exactly n vertices by Fin n and stores a finite set of increasing endpoint pairs. The natural span w counts the colors used in the entire palette from 1 to w. Properness makes the incident colors distinct at each vertex, and their consecutive interval has length equal to the vertex degree, which counts its neighbors. Isolates count toward the order and have empty incident palettes. Disconnected graphs are allowed. The underlying simple graph has an unordered edge for each stored pair. CliqueFree 5 excludes five pairwise adjacent vertices, so the clique number is at most four.

**Theorem 1.1 (The greatest attainable span at odd order).**

$$\forall n \in Nat,\; 3 \le n \Rightarrow \left(\mathrm{Odd}\left(n\right) \Rightarrow \mathrm{IsGreatest}\left(\{w: Nat \mid \exists G \in \mathrm{Coloring}\left(n, w\right),\; \mathrm{CliqueFree}\left(\mathrm{toSimpleGraph}\left(G\right), 5\right)\}, \frac{3 \cdot n - 5}{2}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd.isGreatest_cliqueFree_of_odd` (`✓ std3`). ∎

*Resolves.* `Problems/lin-2026-interval-edge-coloring-clique-free-four-odd` (proved) by `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd.isGreatest_cliqueFree_of_odd`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-interval-edge-coloring-clique-free-four-odd","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd.isGreatest_cliqueFree_of_odd","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The integer quotient is exact because n is odd. IsGreatest gives a coloring at the stated span and bounds every attainable natural span. The carrier includes the edge-empty coloring at span zero. The maximum is positive, so it agrees with Lin’s M₄(n), which requires an edge.

Each color class is a matching. At an even event cut with 2b active vertices, counting matching edges inside the active set bounds the triangular weight sum by the induced edge count. The Turán bound for K₅-free graphs bounds twice that sum by 3b². A discrete minimum principle compares the normalized cut potential with a quadratic, using a unit step at empty cuts. At the two cuts next to the boundaries the unit weight sum is at most one by integrality. The resulting endpoint correction gives 2w ≤ 3n − 4.

The two-edge path attains span two on three vertices. Attaching a four-clique along a color-one edge adds two vertices and three colors while preserving the interval condition. The old vertices induce the old graph, and a clique containing either fresh vertex stays within the attachment. This attains the bound at every odd order n ≥ 3 and fills the r = 4 odd-order part of Lin’s §11 question. Lin’s Theorem 10.2 supplies the even-order case.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd.isGreatest_cliqueFree_of_odd`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts](EventCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential](Potential.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21](../IntervalOrder21/Witness21.md)
