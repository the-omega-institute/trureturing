# The order-23 span-39 obstruction

## Abstract

A solver-free normalized integer profile excludes span 39 at order 23.

**Definition 1.1 (The comparison values).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23.comparison`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23.comparison` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The table is Lin’s order-23 comparison function scaled by 2047. Its entries at 0 and 23 are zero, and the values are symmetric about the midpoint.

**Theorem 1.2 (Closed comparison arithmetic).**

$$\forall x \in Nat,\; \forall w \in Nat,\; ((x \le 23) \land ((w \le x) \land (x + w \le 23))) \Rightarrow (2 \cdot comparison\left(x\right) - comparison\left(x - w\right) - comparison\left(x + w\right) \le 2047 \cdot \mathrm{Int}\left(w\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23.comparison_diff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The closed finite check bounds every admissible second difference by 2047 times the step, including zero steps.

**Theorem 1.3 (The span-39 obstruction).**

$$\mathrm{IsEmpty}\left(\mathrm{Coloring}\left(23, 39\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23.noColoring39` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The normalized profile has endpoint parameter H equal to 57 or 58. The shared six rows and one terminal row close [8,19] for H = 57 and [4,15] for H = 58. Each window contradiction uses the refined event-cut inequality.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23.comparison`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23.comparison_diff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23.noColoring39`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts](../IntervalColoring/EventCuts.md)
