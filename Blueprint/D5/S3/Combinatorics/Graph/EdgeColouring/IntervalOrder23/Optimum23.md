# The maximum interval edge-coloring span at order 23

## Abstract

The greatest attainable span among all simple graphs of order 23 is 38.

**Theorem 1.1 (The bound at every natural span).**

$$\forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(23, s\right),\; s \le 38$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.span_le38` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Any span at least 39 can be truncated to the first 39 colors on the same vertex set, contradicting the span-39 obstruction.

**Theorem 1.2 (The exact order-23 optimum).**

$$\mathrm{IsGreatest}\left(\{s : Nat \mid \mathrm{Nonempty}\left(\mathrm{Coloring}\left(23, s\right)\right)\}, 38\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.exactOptimum23` (`✓ std3`). ∎

*Resolves.* `Problems/lin-2026-interval-edge-coloring-order-23` (proved) by `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.exactOptimum23`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-interval-edge-coloring-order-23","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.exactOptimum23","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The checked 232-edge coloring attains 38, and every attainable natural span is at most 38. This settles the order-23 instance of Lin’s odd-order equality question in §11.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.exactOptimum23`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.span_le38`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23](Potential23.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23](Witness23.md)
