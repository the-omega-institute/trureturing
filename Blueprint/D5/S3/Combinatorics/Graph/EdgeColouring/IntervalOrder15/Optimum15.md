# The maximum interval edge-coloring span at order 15

## Abstract

The greatest attainable span among all simple graphs of order 15 is 23.

**Theorem 1.1 (The span-24 obstruction).**

$$\mathrm{IsEmpty}\left(\mathrm{Coloring}\left(15, 24\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.noColoring24` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Lin’s Theorem 1.1 and Lemma 3.6 give the upper bound 23 at order 15. In Lean, a coloring at span 24 would give a cut profile. The comparison table gives an endpoint sum of 62. The cut-potential theorem would bound this sum by 60, a contradiction.

**Theorem 1.2 (The bound at every natural span).**

$$\forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(15, s\right),\; s \le 23$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.span_le23` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Lin’s Theorem 1.1 and Lemma 3.6 bound every interval edge-coloring span at order 15. The Lean proof shows that a larger span could be truncated to the first 24 colors on the same vertex set, contradicting the obstruction.

**Theorem 1.3 (The exact order-15 optimum).**

$$\mathrm{IsGreatest}\left(\{s : Nat \mid \mathrm{Nonempty}\left(\mathrm{Coloring}\left(15, s\right)\right)\}, 23\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15` (`✓ std3`). ∎

*Resolves.* `Problems/lin-2026-interval-edge-coloring-order-15` (proved) by `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-interval-edge-coloring-order-15","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The checked 92-edge coloring attains 23, and every attainable natural span is at most 23. Labeling any simple graph of order 15 by Fin 15 and sorting the endpoints of each edge preserves the coloring conditions. Lin writes in §11 on printed page 31, “Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15), and determining the remaining non-divisible cases of Mᵣ(n), are natural directions for further work.” This result establishes M(15) = W*(15) and settles the equality question at order 15 only.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.noColoring24`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.span_le23`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts](../IntervalColoring/EventCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15](Potential15.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15](Witness15.md)
