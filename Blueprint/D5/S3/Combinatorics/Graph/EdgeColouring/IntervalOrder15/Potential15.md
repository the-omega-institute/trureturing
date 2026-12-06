# The finite Takagi comparison

## Abstract

The order-15 triangular capacity inequalities rule out a profile of 24 colors.

**Definition 1.1 (Triangular weight).**

$$\forall x \in \mathrm{Nat},\; \forall b \in \mathrm{Nat},\; \forall y \in \mathrm{Nat},\; \mathrm{weight}\left(x, b, y\right) = \mathrm{max}\left(\mathrm{Int}\left(b\right) - \mathrm{max}\left(\mathrm{Int}\left(x\right) - \mathrm{Int}\left(y\right), \mathrm{Int}\left(y\right) - \mathrm{Int}\left(x\right)\right), 0\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.weight` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The contribution of a color at coordinate y is max(b − |x − y|, 0), as an integer.

**Definition 1.2 (Integer comparison values).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.comparison`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.comparison` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The list is indexed from 0 through 15 and contains 0, 31, 47, 60, 64, 75, 75, 68, 68, 75, 75, 64, 60, 47, 31, 0. The n = 15 specialization of the comparison function in Lin’s §3 has these values after multiplication by 15. For x outside the list the definition returns zero.

**Theorem 1.3 (Second differences of the comparison).**

$$\forall x \in \mathrm{Nat},\; \forall b \in \mathrm{Nat},\; ((x \le 15) \land ((b \le x) \land (x + b \le 15))) \Rightarrow (2 \cdot \mathrm{comparison}\left(x\right) - \mathrm{comparison}\left(x - b\right) - \mathrm{comparison}\left(x + b\right) \le 15 \cdot \mathrm{Int}\left(b\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.comparison_diff` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The kernel checks each step satisfying b ≤ x and x + b ≤ 15. This range includes zero steps and every positive step used by the discrete minimum principle.

**Theorem 1.4 (Incompatible endpoint bounds).**

$$\forall coord \in \mathrm{Fin}\left(24\right) \to \mathrm{Nat},\; ((\forall t \in \mathrm{Fin}\left(24\right),\; (1 \le \mathrm{coord}\left(t\right)) \land (\mathrm{coord}\left(t\right) \le 14)) \land (\forall x \in \mathrm{Nat},\; ((0 < x) \land (x < 15)) \Rightarrow ((\forall t \in \mathrm{Fin}\left(24\right),\; \mathrm{coord}\left(t\right) \ne x) \lor (\exists b \in \mathrm{Nat},\; ((0 < b) \land ((b \le x) \land (x + b \le 15))) \land (\sum_{t:\mathrm{Fin}\left(24\right)} (\mathrm{weight}\left(x, b, \mathrm{coord}\left(t\right)\right)) \le \mathrm{Int}\left(b\right) \cdot (2 \cdot \mathrm{Int}\left(b\right) - 1)))))) \Rightarrow (False)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.noProfile24` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

At each interior cut, either there is no color at that coordinate or there is a positive admissible cut width and the triangular capacity bound holds. A cut with no color supplies the comparison step b = 1. The minimum principle gives at least 31 at each endpoint 1 and 14 of the normalized integer potential, while their sum is 15 × (28 − 24) = 60.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.comparison`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.comparison_diff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.noProfile24`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.weight`
