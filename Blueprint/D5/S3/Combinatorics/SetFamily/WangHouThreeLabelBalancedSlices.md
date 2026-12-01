# Balanced slices and equality at critical total width

## Abstract

Balanced full slices realize the optimal family size at critical total width.

**Definition 1.1 (Clipped floor).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.bestLevel`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.bestLevel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

The smaller of k and the floor of 3d/2.

**Definition 1.2 (Clipped ceiling).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.otherBestLevel`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.otherBestLevel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

The smaller of k and the ceiling of 3d/2.

**Definition 1.3 (Sharp single-family size).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.bestSize`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.bestSize` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For m equal to the clipped floor, set S = choose(m+2,2) - 3 choose(m-d+1,2), using natural subtraction. In the theorem range d ≤ k, one has m ≥ d and the binomial difference is nonnegative.

**Theorem 1.4 (Clipped floor lies between d and 2d).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.best_level_range`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.best_level_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For d at most k, the clipped floor is at least d and at most 2d.

**Theorem 1.5 (Size at the clipped floor).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.card_bestSlice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.card_bestSlice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For d at most k, the zero-based box with three caps d and total multiplicity equal to the clipped floor has cardinality S.

**Theorem 1.6 (Quadratic formula for the sharp size).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.bestSize_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.bestSize_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For d at most k, twelve times S equals (3d+3)^2 + 3 - 3(2m-3d)^2 in the integers.

**Theorem 1.7 (Optimal size at width sum 3d).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.card_le_bestSize_of_width_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.card_le_bestSize_of_width_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Let A be nonempty and k-uniform, with d at most k and actual total width 3d. Its cardinality is at most S. Equality is equivalent to A filling its actual box slice, every width equalling d, and its translated level equalling one of the two clipped centre levels.

The quadratic slice identity subtracts a squared penalty for the level and another for unequal widths. Among integer levels at most k, the clipped floor and ceiling minimize the first penalty. The second penalty vanishes exactly for three equal widths.

**Theorem 1.8 (Every listed balanced slice attains S).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.balanced_slice_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.balanced_slice_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Let t be at most k and put d = k-t. Take any nonnegative lower triple whose sum is at most k, and whose translated level is one of the two clipped centre levels. The full box slice between these lower counts and the lower counts plus d has uniform size k, is cross-t-intersecting with itself, and has cardinality S.

**Theorem 1.9 (A pair at the claimed product).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.exists_sharp_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.exists_sharp_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For t at most k, there is a k-uniform family cross-t-intersecting with itself and with squared cardinality S^2. One may put the entire lower-count shift k-m in the first label.

**Theorem 1.10 (The sharp product at width sums 3d).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.critical_width_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.critical_width_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Let t be at most k and let A and B be nonempty k-uniform cross-t-intersecting families. If both actual total widths equal 3d, their product is at most S^2. Equality is equivalent to A and B both being the same full slice between a nonnegative lower triple and that triple plus d, with lower sum at most k and one of the two specified translated levels.

Equality in the product forces equality in both individual size bounds. The endpoint inequalities with all widths d force the two lower triples to coincide. The balanced-slice result proves the converse.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.balanced_slice_attains`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.bestLevel`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.bestSize`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.bestSize_quadratic`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.best_level_range`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.card_bestSlice`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.card_le_bestSize_of_width_sum`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.critical_width_product`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.exists_sharp_pair`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.otherBestLevel`
- Dependency: [D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices](WangHouThreeLabelSlices.md)
