# Multiplicity slices of three-label multiset families

## Abstract

Cross-intersection on three labels gives a width budget and an exact count of the containing box slice.

**Definition 1.1 (Uniform families).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.IsKFamily`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.IsKFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For any label type, a finite family is uniform of size k if every member has total multiplicity k.

**Definition 1.2 (Cross-intersection).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.CrossIntersects`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.CrossIntersects` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For any label type with decidable equality, every opposite pair has multiset intersection of cardinality at least t. The intersection takes the smaller multiplicity at each label.

**Definition 1.3 (Three labels).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.M`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.M` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

The label set is Fin 3. Its three indices represent the three arbitrary labels in the problem.

**Theorem 1.4 (Multiplicity sum).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

The total multiplicity of any multiset on three labels is the sum of its three counts.

**Theorem 1.5 (The three indices).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.fin3_cases`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.fin3_cases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Every index of Fin 3 equals 0, 1, or 2.

**Definition 1.6 (Absolute count difference).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.countGap`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.countGap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For natural counts a and b, add the truncated differences a minus b and b minus a.

**Definition 1.7 (Largest coordinate gap).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.maxGap`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.maxGap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Take the greatest of the three absolute count differences between two multisets.

**Theorem 1.8 (Intersection deficit).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.deficit_eq_max_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.deficit_eq_max_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

If x and y both have cardinality k, the deficit k minus the cardinality of their intersection equals their largest coordinate gap. The three signed differences sum to zero, so the positive and negative totals match and at least one of the two signs has at most one coordinate.

**Theorem 1.9 (Equivalent pointwise inequalities).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.intersection_ge_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.intersection_ge_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For two multisets of size k and t at most k, intersection of size at least t is equivalent to both directed count inequalities at each label with allowance k minus t.

**Definition 1.10 (All multisets of fixed size).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.uniformUniverse`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.uniformUniverse` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Take the image of the finite symmetric power under its underlying multiset map.

**Theorem 1.11 (Membership in the universe).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.mem_uniformUniverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.mem_uniformUniverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

A multiset belongs to the uniform universe exactly when its cardinality is k.

**Theorem 1.12 (Size of the universe).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_uniformUniverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_uniformUniverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

The uniform universe on three labels has cardinality choose(k+2,2), by Mathlib's symmetric-power enumeration.

**Definition 1.13 (A full multiplicity slice).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.boxSlice`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.boxSlice` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Filter the uniform universe by the inclusive lower and upper bounds on the count of each label.

**Theorem 1.14 (Membership in a slice).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.mem_boxSlice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.mem_boxSlice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Membership is equivalent to total multiplicity k and satisfaction of both endpoint inequalities at every label.

**Theorem 1.15 (Disjoint cap excesses).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_zeroBasedSlice_add`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_zeroBasedSlice_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Let s be the total multiplicity and w the three upper caps, with all lower endpoints zero. Assume each cap is at most s and every pair of distinct caps sums to at least s. The slice size plus the sum of choose(s-w(i)+1,2) over the three labels equals choose(s+2,2). A cap violation can be translated by removing w(i)+1 copies of label i. Two distinct cap violations cannot occur in the same multiset.

**Definition 1.16 (Recovering a multiset from its counts).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.ofCounts`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.ofCounts` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Use Mathlib's symmetric-power equivalence for the natural-valued count triple at its own total multiplicity.

**Theorem 1.17 (Cardinality of the reconstructed multiset).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_ofCounts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_ofCounts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

The multiset reconstructed from a count triple has cardinality equal to the sum of the counts.

**Definition 1.18 (Actual coordinate minima).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.lower`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.lower` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For each label, take the minimum of its multiplicities over the given nonempty family.

**Definition 1.19 (Actual coordinate maxima).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.upper`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.upper` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For each label, take the maximum of its multiplicities over the given nonempty family.

**Definition 1.20 (Actual coordinate widths).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.width`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.width` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

At each label, subtract the actual minimum from the actual maximum.

**Definition 1.21 (Translated total multiplicity).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.level`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.level` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Subtract the sum of the actual minima from k.

**Theorem 1.22 (Translation to zero lower bounds).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_boxSlice_translate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_boxSlice_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

If the lower bounds sum to at most k and each is at most its upper bound, subtracting the multiset of lower counts gives a bijection to the zero-based slice with the translated total and the coordinate widths. Hence the slice cardinalities agree.

**Theorem 1.23 (The actual box contains the family).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.subset_boxSlice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.subset_boxSlice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Every nonempty k-uniform family is contained in the full slice between its actual coordinate extrema.

**Theorem 1.24 (Width and lower endpoint).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.width_add_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.width_add_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For a nonempty family, each actual lower endpoint plus its width is the actual upper endpoint.

**Theorem 1.25 (Actual endpoint attainment).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.actual_slice_range`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.actual_slice_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For a nonempty k-uniform family, the translated level is at least each individual width and at most the sum of any two distinct widths. A member attaining one maximum gives the first inequality. A member attaining the minimum in the remaining coordinate gives the second.

**Theorem 1.26 (Sum of the actual minima).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.sum_lower_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.sum_lower_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For a nonempty k-uniform family, its three minima sum to at most k.

**Theorem 1.27 (Size of the actual containing slice).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_actual_boxSlice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_actual_boxSlice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For a nonempty k-uniform family, write s for the translated level and w for the widths. The actual containing slice has choose(s+2,2) minus the sum of choose(s-w(i)+1,2) members.

**Theorem 1.28 (Cross-intersection through endpoints).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.cross_iff_actual_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.cross_iff_actual_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For nonempty k-uniform families A and B and t at most k, cross-intersection holds exactly when each upper endpoint of A is at most the corresponding lower endpoint of B plus k minus t, and each upper endpoint of B satisfies the same inequality against A.

**Theorem 1.29 (Combined width budget).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.width_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.width_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For two nonempty cross-t-intersecting k-uniform families with t at most k, the sum of their six actual widths is at most six times k minus t, with the difference taken before multiplication.

**Definition 1.30 (Squared width differences).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.widthPenalty`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.widthPenalty` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Sum the three squared pairwise width differences in the integers.

**Theorem 1.31 (Nonnegative width penalty).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.widthPenalty_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.widthPenalty_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

The squared width differences sum to a nonnegative integer.

**Theorem 1.32 (Quadratic slice size).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_zeroBasedSlice_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_zeroBasedSlice_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

Under the two hypotheses of the disjoint cap count, write W for the sum of the caps and P for the width penalty. Twelve times the zero-based slice size equals (W+3)^2 + 3 - 3(2s-W)^2 - 2P, with arithmetic in the integers.

**Theorem 1.33 (Quadratic size of the actual slice).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.actual_card_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.actual_card_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For every nonempty k-uniform family the same quadratic identity counts the full slice of its actual box, using its translated level, actual width sum, and squared width differences.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.CrossIntersects`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.IsKFamily`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.M`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.actual_card_quadratic`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.actual_slice_range`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.boxSlice`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_actual_boxSlice`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_boxSlice_translate`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_eq_sum`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_ofCounts`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_uniformUniverse`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_zeroBasedSlice_add`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.card_zeroBasedSlice_quadratic`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.countGap`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.cross_iff_actual_endpoints`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.deficit_eq_max_gap`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.fin3_cases`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.intersection_ge_iff`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.level`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.lower`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.maxGap`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.mem_boxSlice`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.mem_uniformUniverse`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.ofCounts`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.subset_boxSlice`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.sum_lower_le`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.uniformUniverse`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.upper`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.width`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.widthPenalty`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.widthPenalty_nonneg`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.width_add_lower`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.width_budget`
