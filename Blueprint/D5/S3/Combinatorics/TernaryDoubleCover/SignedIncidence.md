# Signed incidence and coordinate avoidance

## Abstract

Signed incidence and coordinate avoidance

**Definition 1.1 (One-coordinate sign).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.colorSign`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.colorSign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

The sign is minus one at the selected color and plus one at the other two colors.

**Definition 1.2 (Point sign).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pointSign`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pointSign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Multiply the one-coordinate signs of a point.

**Definition 1.3 (Box sign).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.boxSign`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.boxSign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Multiply the side sums of the one-coordinate signs.

**Definition 1.4 (Two-element coordinates).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pairCoords`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pairCoords` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Select the coordinates where the box side has cardinality two.

**Definition 1.5 (Active box).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.active`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.active` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

At every two-element coordinate, the test point selects the omitted color.

**Theorem 1.6 (Singleton-side sign).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.singletonSign_eq_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.singletonSign_eq_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

For every box and test point, the product of the side signs over the singleton coordinates is either plus one or minus one.

**Theorem 1.7 (Box sign by activity).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.boxSign_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.boxSign_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

An active box contributes its singleton-side sign times 2 to the power k. An inactive box contributes zero.

**Definition 1.8 (Small-box signed sum).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.lowSign`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.lowSign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Sum the signs of all box occurrences with zero or one two-element side.

**Definition 1.9 (Active two-test boxes).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.activePairs`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.activePairs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Select active box occurrences with exactly two two-element sides.

**Definition 1.10 (Two-test incidence at an axis).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pairsAt`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pairsAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Select two-test occurrences incident to the given axis.

**Theorem 1.11 (Signed residue modulo eight).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.lowSign_mod_eight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.lowSign_mod_eight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

At every test point the small-box signed sum plus four times the number of active two-test occurrences is congruent to two modulo eight under exact double coverage.

**Theorem 1.12 (Coordinate avoidance).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.avoidance_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.avoidance_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

For an exact double cover, fix an axis j with a nonempty allowed color set and at least s allowed colors at each other axis. If every allowed test point admits a change along j with distinct small-box signed residues modulo eight, at least s two-test boxes are incident to j.

**Definition 1.13 (Size classes).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.boxesWith`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.boxesWith` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Select the occurrence indices with a specified number of two-element sides.

**Definition 1.14 (Point-box color counts).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pointMatches`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pointMatches` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Count point-box occurrences whose selected coordinate contains the chosen color.

**Definition 1.15 (One-test color class).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneTests`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneTests` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Select the occurrences with one two-element side whose two-element coordinate is the given axis and whose side omits the given color.

**Definition 1.16 (One-test color counts).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneMatches`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneMatches` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Count the occurrences in the selected one-test color class.

**Theorem 1.17 (Even point-box count).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.point_count_even`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.point_count_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Every exact double cover has an even number of point-box occurrences.

**Theorem 1.18 (Coordinate parity).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.local_parity_constant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.local_parity_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

For an exact double cover, at a fixed coordinate the parity of the combined point-box and one-test color counts is independent of the chosen color.

**Theorem 1.19 (Singleton point-box side).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.point_single`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.point_single` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

When k is zero, each coordinate side has cardinality one.

**Theorem 1.20 (Unique omitted color).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.unique_omitted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.unique_omitted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Every two-element side omits exactly one color.

**Theorem 1.21 (Unique test of a one-test box).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneTest_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneTest_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

A box with one two-element side determines a unique pair of coordinate and omitted color.

**Theorem 1.22 (Total one-test count).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneMatches_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneMatches_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Summing one-test color counts over all coordinates and colors counts each one-test occurrence once.

**Theorem 1.23 (Parity of the one-test count).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.parity_of_one_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.parity_of_one_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Modulo two, the count of one-test occurrences equals one plus half the count of point-box occurrences in an exact double cover.

**Theorem 1.24 (Total two-test incidence).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.sum_pairsAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.sum_pairsAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Summing the two-test incidence counts over all coordinates counts every two-test occurrence twice.

## References

- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.active`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.activePairs`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.avoidance_degree`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.boxSign`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.boxSign_eq`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.boxesWith`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.colorSign`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.local_parity_constant`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.lowSign`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.lowSign_mod_eight`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneMatches`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneMatches_sum`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneTest_unique`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.oneTests`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pairCoords`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pairsAt`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.parity_of_one_count`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pointMatches`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.pointSign`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.point_count_even`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.point_single`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.singletonSign_eq_sign`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.sum_pairsAt`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence.unique_omitted`
- Dependency: [D5/S3/Combinatorics/TernaryDoubleCover/BoxModel](BoxModel.md)
