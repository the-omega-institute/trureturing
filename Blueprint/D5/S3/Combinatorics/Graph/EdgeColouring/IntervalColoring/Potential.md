# The discrete cut-potential comparison

## Abstract

A triangular cut profile bounds the sum of the two interior endpoint values of an integer comparison table.

**Definition 1.1 (The contribution of one color).**

$$\forall x \in Nat,\; \forall b \in Nat,\; \forall y \in Nat,\; \mathrm{weight}\left(x, b, y\right) = \mathrm{max}\left(\mathrm{Int}\left(b\right) - \mathrm{abs}\left(\mathrm{Int}\left(x\right) - \mathrm{Int}\left(y\right)\right), 0\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.weight` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The weight at cut x with step b for a color at y is max(b − |x − y|, 0) in the integers.

**Definition 1.2 (Cut profiles).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.IsCutProfile`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.IsCutProfile` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Every color has an interior coordinate. At each interior cut x, either no color has coordinate x, or there is a positive b with b ≤ x and x + b ≤ n and the sum of the triangular weights is at most b(2b − 1). The sum counts colors with equal coordinates separately.

**Theorem 1.3 (The endpoint bound).**

$$\forall s \in Nat,\; \forall n \in Nat,\; \forall k \in Int,\; \forall V \in Nat \to Int,\; \forall coord \in \mathrm{Fin}\left(s\right) \to Nat,\; ((2 \le n) \land ((0 \le k) \land ((\mathrm{IsCutProfile}\left(n, coord\right)) \land ((V\left(0\right) \le 0) \land ((V\left(n\right) \le 0) \land (\forall x \in Nat,\; \forall b \in Nat,\; ((x \le n) \land ((b \le x) \land (x + b \le n))) \Rightarrow (2 \cdot V\left(x\right) - V\left(x - b\right) - V\left(x + b\right) \le k \cdot \mathrm{Int}\left(n\right) \cdot \mathrm{Int}\left(b\right)))))))) \Rightarrow (V\left(1\right) + V\left(n - 1\right) \le k \cdot \mathrm{Int}\left(n\right) \cdot \left(2 \cdot \mathrm{Int}\left(n\right) - 2 - \mathrm{Int}\left(s\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.comparison_endpoint_bound` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Take n ≥ 2 and a nonnegative integer k. The comparison V is nonpositive at 0 and n. At every admissible pair x,b its second difference is at most knb. The least minimizer of the difference from the normalized cut potential cannot be negative. At an empty cut use step one. Adding the inequalities at 1 and n − 1 gives V(1) + V(n − 1) ≤ kn(2n − 2 − span), with the final subtraction in the integers.

**Definition 1.4 (The cut potential).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The quadratic cut term is reduced by the sum of positive ramps over all colors.

**Definition 1.5 (The scaled normalized potential).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.normalized`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.normalized` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Subtract the potential from its endpoint chord and scale by the integer factors.

**Theorem 1.6 (Triangular second differences).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_diff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_diff` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The sum of triangular weights measures the second difference of the ramp terms.

**Theorem 1.7 (Pointwise comparison).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.comparison_pointwise_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.comparison_pointwise_bound` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The least-minimizer argument applies at every cut, with step one at an empty cut.

**Theorem 1.8 (Endpoint values and slope).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_endpoints` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The potential vanishes at zero and one. The slope at the last cut counts every color once.

**Theorem 1.9 (Extracting window multiplicity).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_window`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_window` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The difference of boundary slopes equals twice the window length minus the number of colors in the closed window.

**Theorem 1.10 (Scalar lower bound).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Every ramp is at most x−1, so all span many ramps give the stated bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.IsCutProfile`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.comparison_endpoint_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.comparison_pointwise_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.normalized`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_diff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_endpoints`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_window`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.weight`
