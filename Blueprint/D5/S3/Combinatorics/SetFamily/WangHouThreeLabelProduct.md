# Wang–Hou’s exact product for three labels

## Abstract

The exact three-label product and all maximizing pairs for Wang and Hou’s multiset problem.

Wang and Hou ask for the maximum product of two cross-t-intersecting families of k-multisets in Problem 5.4 of The maximal sum of sizes of cross intersecting families for multisets. The theorem below determines the product and every optimizer for three labels. Source: https://arxiv.org/html/2411.02960v1#S5.Thmthm4 .

**Theorem 1.1 (Full intersection forces common singletons).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.top_threshold_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.top_threshold_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For nonempty k-uniform families, cross-k-intersection is equivalent to both families being the same singleton with a member of cardinality k.

**Theorem 1.2 (The product at t = k).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.top_threshold_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.top_threshold_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For k-uniform cross-k-intersecting families, including empty families, the product is at most one. Equality holds exactly for common singletons of a k-multiset.

**Theorem 1.3 (The product at t = 0).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.zero_threshold_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.zero_threshold_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For any two k-uniform families, their product is at most choose(k+2,2)^2. Equality holds exactly for two copies of the whole k-uniform universe.

**Theorem 1.4 (Strict comparison away from equal critical widths).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.strict_width_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.strict_width_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Let t be strictly below k and put d = k-t. Take nonempty k-uniform families with actual width sums W and V. If W+V is at most 6d and the ordered pair (W,V) differs from (3d,3d), their product is strictly below S^2. The width budget alone suffices.

The quadratic slice size bounds the family size after clipping its centre level to k. Integer polynomial inequalities compare the two clipped quadratics to their common-centre value. For an odd target width below 2k, the nearest unequal widths have an additional penalty because neither width sum is divisible by three. At distance at least two the unpenalized product is already strictly below S^2.

**Theorem 1.5 (The bound and every equality case).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.three_label_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.three_label_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For natural numbers t ≤ k, let A and B be arbitrary finite families of k-multisets on three labels such that every cross pair has intersection cardinality at least t. Let d = k-t and m = min(k, floor(3d/2)). The product of the family sizes is at most S^2, where S = choose(m+2,2) - 3 choose(m-d+1,2).

Equality holds exactly when A and B are the same full slice. Its lower triple is nonnegative, its upper triple is obtained by adding d in each coordinate, and its lower sum is at most k. Subtracting that sum from k gives either m or min(k, ceil(3d/2)). All members have total multiplicity k.

The endpoint t = 0 gives two copies of the full universe. At t = k the maximizing pairs are common singletons, including the one containing the empty multiset at k = 0. An empty family gives product zero, strictly below the maximum. For positive interior thresholds, the width budget and strict comparison force both width sums to be 3d at equality. The sharp critical-width result then classifies the pair.

**Theorem 1.6 (Attainment of the greatest product).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.three_label_maximum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.three_label_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For every t ≤ k, S^2 is the greatest element of the set of attainable products. The exact product bound applies to every feasible pair, and the balanced-slice construction supplies a pair attaining the bound.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.strict_width_product`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.three_label_maximum`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.three_label_product`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.top_threshold_iff`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.top_threshold_product`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.zero_threshold_product`
- Dependency: [D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices](WangHouThreeLabelBalancedSlices.md)
