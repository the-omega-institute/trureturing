# The two-label product maximum

## Abstract

Wang–Hou Problem 5.4 in native uniform multiset semantics.

**Definition 1.1 (Uniform multiset families).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.IsKFamily`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.IsKFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For naturals k and finite families A of multisets on Fin 2, IsKFamily k A means every member has total multiplicity k.

**Definition 1.2 (Cross intersection).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.CrossIntersects`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.CrossIntersects` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For naturals t and families A and B of multisets on Fin 2, every member of A has intersection of total multiplicity at least t with every member of B.

**Definition 1.3 (Multiset indexed by a multiplicity).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.multisetAt`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.multisetAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For natural k and a, multisetAt k a contains a zero copies and k-a one copies, with natural subtraction. At a <= k its total multiplicity is k.

**Definition 1.4 (Interval of multiplicities).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.intervalFamily`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.intervalFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For natural k, lo, hi, intervalFamily k lo hi is the image of the closed integer interval of natural numbers lo through hi under multisetAt k.

**Theorem 1.5 (Sharp bound and all equality cases).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.card_product_le_and_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.card_product_le_and_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For natural k,t with t <= k and any two uniform k-multiset families A,B on Fin 2 satisfying CrossIntersects t A B, their cardinality product is at most (k-t+1)^2. Equality holds exactly when there is a natural lo with lo+(k-t) <= k and both families equal intervalFamily k lo (lo+(k-t)). The zero counts identify the multisets; cross-intersection bounds all cross differences by k-t. The sum of the interval hull cardinalities is at most 2(k-t+1), and equality forces both hulls to be full and identical.

**Theorem 1.6 (Exact two-label maximum).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.isGreatest_card_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.isGreatest_card_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For every natural k,t with t <= k, (k-t+1)^2 is the greatest element of the set of all cardinality products of cross-t-intersecting uniform k-multiset families on Fin 2. Taking both families to be the interval from zero through k-t realizes the bound.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.CrossIntersects`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.IsKFamily`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.card_product_le_and_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.intervalFamily`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.isGreatest_card_product`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.multisetAt`
