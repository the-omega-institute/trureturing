# Event cuts and the upper bound

## Abstract

The matching-capacity inequalities exclude 24 colors. Truncation extends the bound to every larger palette.

**Theorem 1.1 (No coloring of span 24).**

$$\mathrm{IsEmpty}\left(\mathrm{Coloring}\left(24\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Events15.noColoring24` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Each nonempty spectrum contributes an entry and an exit. An empty spectrum contributes two dummy events after the palette, giving 30 ordered events in total. Each even cut 2x has 2b active vertices with b ≤ x and x + b ≤ 15. Between two cuts each change of vertex membership consumes a distinct event. These facts give the triangular constraints on the 24 color coordinates.

**Theorem 1.2 (A universal upper bound at order 15).**

$$\forall s \in \mathrm{Nat},\; \forall G \in \mathrm{Coloring}\left(s\right),\; s \le 23$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Events15.span_le23` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

If an interval edge coloring used at least 24 colors, its truncation to the first 24 colors would give a span-24 coloring on the same vertex carrier.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Events15.noColoring24`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Events15.span_le23`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15](Coloring15.md)
