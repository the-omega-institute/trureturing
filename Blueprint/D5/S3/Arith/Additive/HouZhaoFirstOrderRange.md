# Minimum weight of ternary first-order Hou–Zhao codes

## Abstract

In every input dimension at least two, the attainable minimum weights of the original ternary first-order Hou–Zhao codes are four and five. Minimum weight at least five forces full parity rank.

**Theorem 1.1 (Attainable minimum weights).**

$$\forall n \in \mathrm{Nat},\; 2 \le n \Rightarrow (\forall d \in \mathrm{ENat},\; (\exists h \in (\operatorname{Fin}\left(n\right) \to \operatorname{ZMod}\left(3\right)) \to (\operatorname{Fin}\left(n\right) \to \operatorname{ZMod}\left(3\right)),\; \operatorname{SumFree}\left(\operatorname{ZMod}\left(3\right), 1, h\right) \land \operatorname{minimumWeight}\left(\operatorname{ZMod}\left(3\right), n, 1, h\right) = d) \Leftrightarrow (d = 4 \lor d = 5))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HouZhaoFirstOrderRange.houZhaoFirstOrderRange` (`✓ std3`). ∎

*Resolves.* `Problems/hou-zhao-2026-ternary-first-order-distance-range` (proved) by `D5/S3/Arith/Additive/HouZhaoFirstOrderRange.houZhaoFirstOrderRange`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hou-zhao-2026-ternary-first-order-distance-range","declaration_gid":"D5/S3/Arith/Additive/HouZhaoFirstOrderRange.houZhaoFirstOrderRange","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Xiang-Dong Hou and Shujun Zhao (2026). *Further Results on Sum-Freedom of Binary and q-ary Functions*. DOI: [10.48550/arXiv.2609.31489](https://doi.org/10.48550/arXiv.2609.31489). URL: <https://arxiv.org/abs/2609.31489v1>.

*Commentary.*

In v1, §4.2, printed p. 14, Hou and Zhao ask for the ranges of dimension and minimum weight immediately after Theorem 4.6. Version 2 retains the code in (4.7) and omits the question paragraph. Here the field is ternary and the sum-freedom order is one. The input dimension n is any natural number at least two, and d ranges over all extended naturals.

SumFree requires a nonzero sum of the map values on every affine line. The original code is the kernel of the rows 1, the n input coordinates and the n output coordinates, evaluated on all N = 3ⁿ points. The minimum weight is the infimum of the Hamming weights of nonzero kernel words and has value infinity for the zero code.

The constant and input-coordinate checks exclude weights one and two. At weight three the constant check forces three equal coefficients. The input points then sum to zero and form an affine line. The output check would make the sum on that line zero, contrary to sum-freedom.

On m positions, the ternary words of weight at most two number 1 + 2m². If the minimum weight is at least six, discard one position, extend the remaining words by zero and take syndromes modulo the span of the discarded column. That column is nonzero by the constant row. A collision would give a nonzero kernel word of weight at most five. The quotient has size at most 3^(2n) = N², which is smaller than 1 + 2(N−1)² for N ≥ 9.

Coordinatewise squaring is sum-free and has a signed rectangle of weight four on two coordinate axes. For distance five, identify the coordinate space linearly with the field of 3ⁿ elements and square there. The line sum in direction v is −v². A word of weight four would have two coefficients of each sign after scaling, making the two corresponding pairs of support points agree in their sum and sum of squares. In characteristic three this determines their product and forces the pairs to share a point.

**Theorem 1.2 (Kernel dimension at minimum weight at least five).**

$$\forall n \in \mathrm{Nat},\; \forall h \in (\operatorname{Fin}\left(n\right) \to \operatorname{ZMod}\left(3\right)) \to (\operatorname{Fin}\left(n\right) \to \operatorname{ZMod}\left(3\right)),\; 5 \le \operatorname{minimumWeight}\left(\operatorname{ZMod}\left(3\right), n, 1, h\right) \Rightarrow \operatorname{codeDim}\left(n, 1, h\right) = 3^{n} - 2 \cdot n - 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HouZhaoFirstOrderRange.houZhaoFirstOrderDimensionAtLeastFive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xiang-Dong Hou and Shujun Zhao (2026). *Further Results on Sum-Freedom of Binary and q-ary Functions*. DOI: [10.48550/arXiv.2609.31489](https://doi.org/10.48550/arXiv.2609.31489). URL: <https://arxiv.org/abs/2609.31489v1>.

*Commentary.*

For every natural n and every map on the corresponding ternary coordinate space, minimum weight at least five implies the displayed dimension. The threshold is in the extended naturals and includes infinity for the zero code. The dimension formula uses natural-number subtraction.

When the minimum weight is at least five, the syndromes of distinct words of weight at most two on all N positions are distinct. There are 1 + 2N² such words. A parity rank of at most 2n would give at most N² syndromes. Thus the rank is 2n + 1 and rank–nullity gives the original kernel dimension.

## References

- Truth anchor: `D5/S3/Arith/Additive/HouZhaoFirstOrderRange.houZhaoFirstOrderDimensionAtLeastFive`
- Truth anchor: `D5/S3/Arith/Additive/HouZhaoFirstOrderRange.houZhaoFirstOrderRange`
- Dependency: [D5/S3/Arith/Additive/HouZhaoTernaryPlaneRange](HouZhaoTernaryPlaneRange.md)
- Dependency: [D5/S3/Arith/SumFreeCodeDimensionRefutation](../SumFreeCodeDimensionRefutation.md)
- Dependency: [D5/S3/Arith/SumFreeCodeMinimumWeightRefutation](../SumFreeCodeMinimumWeightRefutation.md)
