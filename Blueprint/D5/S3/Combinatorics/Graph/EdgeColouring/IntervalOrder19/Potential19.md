# The order-19 integer comparison table

## Abstract

The finite differences of the comparison table are bounded by 9709 times the step.

**Definition 1.1 (The comparison values).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19.comparison`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19.comparison` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The table multiplies the order-19 comparison function in Lin’s §3 by 9709. The values at 0 and 19 are zero. The values at 1 and 18 are both 22173. The definition returns zero outside the table.

**Theorem 1.2 (All admissible second differences).**

$$\forall x \in Nat,\; \forall b \in Nat,\; ((x \le 19) \land ((b \le x) \land (x + b \le 19))) \Rightarrow (2 \cdot comparison\left(x\right) - comparison\left(x - b\right) - comparison\left(x + b\right) \le 9709 \cdot \mathrm{Int}\left(b\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19.comparison_diff` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

For natural x,b with x ≤ 19, b ≤ x and x + b ≤ 19, the second difference is at most 9709b. The finite check covers all 110 admissible pairs, including zero steps.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19.comparison`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19.comparison_diff`
