# The maximum interval edge-coloring span at order 21

## Abstract

The greatest attainable span among all simple graphs of order 21 is 34.

**Theorem 1.1 (The span-35 obstruction).**

$$\mathrm{IsEmpty}\left(\mathrm{Coloring}\left(21, 35\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.noColoring35` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The refined event path gives a normalized integer profile with H between 50 and 55. The fourteen certified boxes exclude every profile satisfying the triangular and overlapping-window inequalities.

**Theorem 1.2 (The bound at every natural span).**

$$\forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(21, s\right),\; s \le 34$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.span_le34` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Any span at least 35 can be truncated to the first 35 colors on the same vertex set, contradicting the certified obstruction.

**Theorem 1.3 (The exact order-21 optimum).**

$$\mathrm{IsGreatest}\left(\{s : Nat \mid \mathrm{Nonempty}\left(\mathrm{Coloring}\left(21, s\right)\right)\}, 34\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.exactOptimum21` (`✓ std3`). ∎

*Resolves.* `Problems/lin-2026-interval-edge-coloring-order-21` (proved) by `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.exactOptimum21`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-interval-edge-coloring-order-21","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.exactOptimum21","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The general four-clique attachment construction applied to a color-1 edge of the order-19 witness attains 34. Every attainable natural span is at most 34. Labeling any simple graph of order 21 by Fin 21 and sorting the endpoints preserves the coloring conditions. Lin asks in §11 which odd orders attain W*(n). At order 21 the published upper bound is W*(21)=35, so the equality fails.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.exactOptimum21`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.noColoring35`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.span_le34`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Arithmetic](Arithmetic.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21](Witness21.md)
