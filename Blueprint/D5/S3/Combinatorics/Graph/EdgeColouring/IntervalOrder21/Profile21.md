# Normalized potential inequalities at order 21

## Abstract

Every order-21 span-35 coloring gives a normalized integer profile.

**Definition 1.1 (Index type).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.Idx`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.Idx` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Index type for the normalized potential.

**Definition 1.2 (Cut index).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.atIndex`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.atIndex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Cut index for the normalized potential.

**Definition 1.3 (Interior cuts).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.interior`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.interior` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Interior cuts for the normalized potential.

**Definition 1.4 (Left index).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.left`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.left` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Left index for the normalized potential.

**Definition 1.5 (Right index).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.right`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.right` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Right index for the normalized potential.

**Definition 1.6 (Positive comparison step).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.step`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.step` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Positive comparison step for the normalized potential.

**Definition 1.7 (Required second difference).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.demand`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.demand` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Required second difference for the normalized potential.

**Definition 1.8 (Potential and width inequalities).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.Profile`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.Profile` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The constraints apply at every interior cut. A zero width imposes the step-one second difference 2, and a positive width imposes a second difference of at least that width. Adjacent widths differ by at most one. For 1 ≤ x ≤ y < 21 with y−x < b(x)+b(y), the order-only consequence of Lin’s Theorem 11.1 bounds the number of colors in [x,y] by min(20, y−x+b(x)+b(y)−1), since the maximum degree is at most 20. In potential coordinates this gives Z(x)−Z(x−1)+Z(y)−Z(y+1) ≥ 2(y−x+1)−min(20, y−x+b(x)+b(y)−1).

**Definition 1.9 (The integral comparison table).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.comparison`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.comparison` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The comparison values have denominator 63 before scaling.

**Definition 1.10 (Normalized scalar bounds).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.InitialBounds`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.InitialBounds` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Z is integer valued with endpoints Z(0)=0, Z(1)=2, Z(20)=45−H and Z(21)=42−H. The interior lower bounds come from the scaled comparison and the upper bounds from the total color multiplicity 35. Every width lies between zero and min(x,21−x).

**Theorem 1.11 (Extraction from a coloring).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.normalized_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.normalized_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The comparison inequalities at both endpoints force H between 50 and 55. The potential Z=2x−C(x) is integral. The triangular identity, adjacent-width estimate and exact window multiplicity give all profile inequalities.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.Idx`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.InitialBounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.Profile`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.atIndex`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.comparison`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.demand`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.interior`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.left`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.normalized_profile`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.right`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.step`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts](../IntervalColoring/EventCuts.md)
