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

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.IsCutProfile`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.comparison_endpoint_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.weight`
