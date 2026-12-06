# The maximum interval edge-coloring span at order 15

## Abstract

The greatest attainable span among all simple graphs of order 15 is 23.

**Theorem 1.1 (The span-24 obstruction).**

$$\mathrm{IsEmpty}\left(\mathrm{Coloring}\left(15, 24\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.noColoring24` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

A coloring at span 24 would give a cut profile. The comparison table gives an endpoint sum of 62. The cut-potential theorem would bound this sum by 60, a contradiction.

**Theorem 1.2 (The bound at every natural span).**

$$\forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(15, s\right),\; s \le 23$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.span_le23` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

A larger span could be truncated to the first 24 colors on the same vertex set, contradicting the obstruction.

**Theorem 1.3 (The exact order-15 optimum).**

$$\mathrm{IsGreatest}\left(\{s : Nat \mid \mathrm{Nonempty}\left(\mathrm{Coloring}\left(15, s\right)\right)\}, 23\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The checked 92-edge coloring attains 23, and every attainable natural span is at most 23. Labeling any simple graph of order 15 by Fin 15 and sorting the endpoints of each edge preserves the coloring conditions. The resulting maximum equals Lin’s W*(n) at n = 15 and settles this order in the odd-order equality question of §11.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.noColoring24`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.span_le23`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts](../IntervalColoring/EventCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15](Potential15.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15](Witness15.md)
