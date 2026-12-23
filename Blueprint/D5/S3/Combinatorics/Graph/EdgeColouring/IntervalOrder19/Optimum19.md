# The maximum interval edge-coloring span at order 19

## Abstract

The greatest attainable span among all simple graphs of order 19 is 31.

**Theorem 1.1 (The span-32 obstruction).**

$$\mathrm{IsEmpty}\left(\mathrm{Coloring}\left(19, 32\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.noColoring32` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Lin’s Theorem 1.1 and Lemma 3.6 give the upper bound 31 at order 19. In Lean, a coloring at span 32 would give a cut profile. The comparison table gives an endpoint sum of 44346. The cut-potential theorem would bound this sum by 38836, a contradiction.

**Theorem 1.2 (The bound at every natural span).**

$$\forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(19, s\right),\; s \le 31$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.span_le31` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Lin’s Theorem 1.1 and Lemma 3.6 bound every interval edge-coloring span at order 19. The Lean proof shows that a larger span could be truncated to the first 32 colors on the same vertex set, contradicting the obstruction.

**Theorem 1.3 (The exact order-19 optimum).**

$$\mathrm{IsGreatest}\left(\{s : Nat \mid \mathrm{Nonempty}\left(\mathrm{Coloring}\left(19, s\right)\right)\}, 31\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.exactOptimum19` (`✓ std3`). ∎

*Resolves.* `Problems/lin-2026-interval-edge-coloring-order-19` (proved) by `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.exactOptimum19`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-interval-edge-coloring-order-19","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.exactOptimum19","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The checked 152-edge coloring attains 31, and every attainable natural span is at most 31. Labeling any simple graph of order 19 by Fin 19 and sorting the endpoints of each edge preserves the coloring conditions. Lin writes in §11 on printed page 31, “Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15), and determining the remaining non-divisible cases of Mᵣ(n), are natural directions for further work.” This result establishes M(19) = W*(19) and settles the equality question at order 19 only.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.exactOptimum19`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.noColoring32`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.span_le31`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts](../IntervalColoring/EventCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19](Potential19.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Witness19](Witness19.md)
