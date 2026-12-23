# Finite cooling-code bounds with a remainder

## Abstract

An incidence remainder gives a floor bound, and the first positive-remainder length has an exact two-class case.

**Theorem 1.1 (The floor upper bound).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.finite_cpecc_support_floor_upper_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.finite_cpecc_support_floor_upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shuangqing Liu, Qianfei Zhang, Shikang Yu, Menglong Zhang, Lijun Ji (2026). *Optimal bounds for (n,t,w,w−2)-constant-power error-correcting cooling codes*. URL: <https://arxiv.org/abs/2611.34386v1>.

*Commentary.*

Let P be a finite indexed family of information classes on n points. Each word is a w-subset, each deletion of t points misses a word in every class, and words in different classes meet in at most one point. Put k = w + t. Assume k ≤ n, 1 ≤ t, t + 3 < w, 1 ≤ g, k − 1 divides n − g, and k(k + g − 2) ≤ 2B(w,t). Then the number of classes is at most the floor of n(n − g)/(k(k − 1)).

Write R = (n − g)/(k − 1) and nR = kJ + s with 0 ≤ s < k. Select a k-clique from each of the b shadows containing one. A point covered r times has incidence deficit R − r and leave degree (g − 1) + (k − 1)(R − r). The threshold implies g < w because 2B(w,t) ≤ k(k + w − 3). Every supported point in a remaining shadow has degree at least w − 1, while a point of zero deficit has leave degree g − 1. Thus all remaining shadows lie on positive-deficit points. Twice the edge count of this induced leave is at most (k + g − 2)(k(J − b) + s), which is strictly less than 2B(w,t)(J − b + 1). Each remaining shadow uses at least B(w,t) distinct edges, so there are at most J − b remaining classes.

**Theorem 1.2 (Optimum at length 2k − 1).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.first_positive_remainder_support_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.first_positive_remainder_support_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shuangqing Liu, Qianfei Zhang, Shikang Yu, Menglong Zhang, Lijun Ji (2026). *Optimal bounds for (n,t,w,w−2)-constant-power error-correcting cooling codes*. URL: <https://arxiv.org/abs/2611.34386v1>.

*Commentary.*

Let k = w + t, 1 ≤ t, and t + 3 < w. If the number of pairs among 2k − 1 points is less than 3B(w,t), every support family on those points has at most two classes, and a two-class family exists. Two k-blocks meeting at one point give attainment by taking all w-subsets in each block.

When every shadow is k-clique-free, three shadows would exceed the total pair count. When one shadow contains a k-clique, choose two points outside it and delete t other points outside it. A surviving word of any other class uses at most one point of the clique, so it must contain all w − 1 undeleted points outside it. Two other classes would share the chosen pair.

**Theorem 1.3 (Deletion size two).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.first_positive_remainder_support_optimum_t2`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.first_positive_remainder_support_optimum_t2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shuangqing Liu, Qianfei Zhang, Shikang Yu, Menglong Zhang, Lijun Ji (2026). *Optimal bounds for (n,t,w,w−2)-constant-power error-correcting cooling codes*. URL: <https://arxiv.org/abs/2611.34386v1>.

*Commentary.*

For every w ≥ 6, the optimum at length 2w + 3 and deletion size two is exactly two. Here B(w,2) = w² and the strict threshold follows from the positive difference (w − 6)² + 7(w − 6) + 3 between 3w² and the ambient pair count.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.finite_cpecc_support_floor_upper_bound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.first_positive_remainder_support_optimum`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.first_positive_remainder_support_optimum_t2`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/GroupDivisibleDesign](GroupDivisibleDesign.md)
