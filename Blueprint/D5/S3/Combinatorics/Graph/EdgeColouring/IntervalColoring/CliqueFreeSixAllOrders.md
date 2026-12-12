# The clique-restricted maximum interval edge-coloring span

## Abstract

The exact maximum interval edge-coloring span of K₇-free simple graphs at every order n ≥ 2.

Coloring n w labels exactly n vertices by Fin n and stores edges as increasing endpoint pairs. Every color from 1 to w occurs. Incident colors are distinct and form a consecutive interval at each nonisolated vertex. Isolates count toward the order, and disconnected graphs are allowed. CliqueFree 7 excludes seven pairwise adjacent vertices in the underlying simple graph.

**Theorem 1.1 (The greatest attainable span at every order n ≥ 2).**

$$\forall n \in Nat,\; 2 \le n \Rightarrow \mathrm{IsGreatest}\left(\{w: Nat \mid \exists G \in \mathrm{Coloring}\left(n, w\right),\; \mathrm{CliqueFree}\left(\mathrm{toSimpleGraph}\left(G\right), 7\right)\}, if n = 2 then 1 else if n = 4 then 4 else \frac{5 \cdot n - 9}{3}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixAllOrders.isGreatest_cliqueFree_seven_all_orders` (`✓ std3`). ∎

*Resolves.* `Problems/lin-2026-interval-edge-coloring-clique-free-six-all-orders` (proved) by `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixAllOrders.isGreatest_cliqueFree_seven_all_orders`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-interval-edge-coloring-clique-free-six-all-orders","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixAllOrders.isGreatest_cliqueFree_seven_all_orders","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The optimum in the display is the natural-number expression if n = 2 then 1 else if n = 4 then 4 else (5*n-9)/3. IsGreatest asserts attainment and bounds every attainable natural span. The carrier allows span zero for the edge-empty graph. The optimum is positive throughout the stated range, so it agrees with Lin’s M₆(n), which requires an edge.

Lin’s Theorem 10.2 gives M₆(n) ≤ ⌊F₆(n)⌋ at every order n ≥ 2. Write ρ(z) for the indicator that three does not divide z. Equation (25) gives h(n/6) = ρ(n)/9, and 𝒯(1/6) = 1/2. Thus F₆(n) = 5n/3 − 3 + 4ρ(n)/(3n), whose floor is the displayed bound, including n = 2 and n = 4. The theorem’s equality clause for r = 6 covers the even multiples of three. [Lin v1, Theorem 10.2](https://arxiv.org/html/2612.05310v1#S10.Thmtheorem2)

At a cut with 2b active vertices, counting edges within the active set and applying Turán’s bound gives 3T + 2ρ(b) ≤ 5b² for the triangular weight sum T. Compare the normalized cut potential Q with V(x) = nx(n − x) + 4nρ(x) − 4xρ(n). The affine term makes V vanish at both boundaries and has zero second difference. An empty interior cut admits a unit step with zero triangular weight.

The discrete minimum principle gives V(1) ≤ Q(1). Apply the same comparison to x ↦ Q(n − x), taking the step at the original cut n − x. Reflection swaps the two neighbors and preserves the centered second difference, giving V(1) ≤ Q(n − 1). The endpoint identity yields 3nw ≤ n(5n − 9) + 4ρ(n). Integrality gives the displayed bounds, including 1 and 4 at orders two and four.

The order-3g theorem attains 5g − 3 for g ≥ 1. At order 3g + 1 with g ≥ 2, use Lin’s pendant extension from the proof of Corollary 10.6. A pendant edge in the next color extends a palette that contains the old last color and attains 5g − 2. [Lin v1, Corollary 10.6](https://arxiv.org/html/2612.05310v1#S10.Thmtheorem6)

At order 3g + 2 with g ≥ 1, a four-clique attached along a color-one edge adds two vertices and three colors, attaining 5g. The old vertices induce the old graph, and every clique meeting a fresh vertex lies in the attachment. The single edge and its four-clique extension attain spans 1 and 4.

The new K₇-free attaining families at orders 3g + 1 and 3g + 2, together with the small-order witnesses and the order-3g result, settle the r = 6 question in §11. [Lin v1, §11](https://arxiv.org/html/2612.05310v1#S11)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixAllOrders.isGreatest_cliqueFree_seven_all_orders`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd](CliqueFreeFourOdd.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree](CliqueFreeSixOrderThree.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring](Coloring.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts](EventCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential](Potential.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate](WitnessCertificate.md)
