# Finite perturbation comparisons

## Abstract

Counting graphs with signed degree constraints gives the two comparison bounds for the normalized ratios.

All graphs live on one fixed finite label type. Integer degrees make an impossible negative degree vector yield an empty realization fiber. Edge deletion, local switches and complementation give the inequalities of Erdős, Miklós and Soukup, Appendix Theorem 6.2(a,c) (arXiv:2405.12013v2).

**Definition 1.1 (Signed vertex degree).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.zdeg`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.zdeg` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

View the number of neighbors as an integer.

**Definition 1.2 (A label indicator).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.mark`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.mark` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The mark is one at the selected label and zero elsewhere.

**Definition 1.3 (Signed base fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.Base`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.Base` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the graphs whose integer degrees agree pointwise with the given vector.

**Definition 1.4 (Signed perturbation fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.Perturbed`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.Perturbed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A graph belongs if there are distinct ordered labels at which the two prescribed integer changes give its degree vector. Each graph is counted once.

**Definition 1.5 (The upward fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.Up`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.Up` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Increase both selected degrees by one.

**Definition 1.6 (The downward fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.Down`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.Down` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Decrease both selected degrees by one.

**Definition 1.7 (The mixed fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.Mixed`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.Mixed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Decrease the first degree by one and increase the second degree by one.

**Theorem 1.8 (Upper comparison for the upward count).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.up_count_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.up_count_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Delete an edge incident with an increased vertex. If the edge meets the other increased vertex, the result is a base graph. Otherwise it belongs to the mixed fiber.

**Theorem 1.9 (Upper comparison for the mixed count).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.mixed_count_le_up`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.mixed_count_le_up` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A missing edge at the decreased vertex gives a two-label recovery record. The other case uses a switch and a four-label record. Both recover the mixed graph from an upward graph.

**Definition 1.10 (The complement degree vector).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.complDegree`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.complDegree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the current degree and one from the number of labels.

**Theorem 1.11 (Upper comparison for the downward count).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.down_count_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.down_count_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complementation turns downward perturbations into upward perturbations and exchanges the two labels of a mixed perturbation.

**Theorem 1.12 (Upper comparison by the downward count).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.mixed_count_le_down`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.mixed_count_le_down` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use complementation in the comparison between mixed and upward fibers.

**Definition 1.13 (Natural and signed base fibers).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.baseEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.baseEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural vertex degree determines the signed degree after casting.

**Theorem 1.14 (Agreement of base counts).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.base_count_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.base_count_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fiber equivalence preserves the realization count.

**Theorem 1.15 (Upward count split over unordered pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.up_count_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.up_count_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a given graph its integer degree difference determines the two increased labels as an unordered pair.

**Definition 1.16 (Signed change on an unordered pair).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.signedPair`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.signedPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the same integer increment at the two labels of the unordered pair.

**Theorem 1.17 (Downward count split over unordered pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.down_count_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.down_count_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The degree difference of minus one identifies the two decreased labels uniquely as an unordered pair.

**Definition 1.18 (Distinct ordered labels).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.OrderedPair`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.OrderedPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Order distinguishes the roles of the decreased and increased labels.

**Definition 1.19 (Signed change on an ordered pair).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.signedMixed`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.signedMixed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the indicator of the first label and add the indicator of the second.

**Theorem 1.20 (Mixed count split over ordered pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.mixed_count_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.mixed_count_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The degree differences of minus one and plus one identify their respective labels uniquely.

**Definition 1.21 (The upward ratio over the reals).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.upRatio`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.upRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cast the rational upward ratio to the reals.

**Definition 1.22 (The downward ratio).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.downRatio`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.downRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Divide the downward count by the base realization count over the reals.

**Definition 1.23 (The mixed ratio).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.mixedRatio`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Appendix.mixedRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Divide the mixed count by the same base realization count.

**Theorem 1.24 (The numerator of the upward ratio).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.upRatio_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.upRatio_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unordered pair sum can be replaced by the cardinality of the signed upward fiber.

**Theorem 1.25 (Normalized Appendix inequalities).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.appendixBounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.appendixBounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a graphic vector the common denominator is positive. Divide the finite comparison inequalities by that denominator.

**Theorem 1.26 (Two-sided comparison of upward and downward ratios).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Appendix.normalized_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Appendix.normalized_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive number of labels, eliminate the mixed ratio from the normalized Appendix inequalities to compare the upward and downward ratios directly.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.Base`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.Down`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.Mixed`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.OrderedPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.Perturbed`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.Up`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.appendixBounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.baseEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.base_count_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.complDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.downRatio`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.down_count_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.down_count_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.mark`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.mixedRatio`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.mixed_count_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.mixed_count_le_down`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.mixed_count_le_up`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.normalized_comparison`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.signedMixed`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.signedPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.upRatio`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.upRatio_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.up_count_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.up_count_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Appendix.zdeg`
- Dependency: [D5/S3/Combinatorics/Graph/PStability/Join](Join.md)
- Dependency: [D5/S3/Combinatorics/Graph/PStability/PaddingScale](PaddingScale.md)
