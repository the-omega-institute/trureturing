# Crossing rigidity on coordinate planes

## Abstract

Crossing rigidity on coordinate planes

**Definition 1.1 (Encoded side).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Side`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Side` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

A Boolean distinguishes singleton sides from two-element sides. In the latter case the color is the omitted color.

**Definition 1.2 (Singleton encoding).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.sng`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.sng` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

The constructor encodes the side containing just the selected color.

**Definition 1.3 (Pair encoding).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.prm`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.prm` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

The constructor encodes the two-element side omitting the selected color.

**Definition 1.4 (Encoded membership).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.memb`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.memb` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

A color belongs to a singleton if it equals the selected color and to a pair if it differs from the omitted color.

**Definition 1.5 (Exact planar multiplicities).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.IsExactDC`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.IsExactDC` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

The sum of the box multiplicities containing each point of the ternary square is two.

**Definition 1.6 (Pair-only row).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.rowPairOnly`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.rowPairOnly` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

On the selected row all three two-element horizontal traces occur with multiplicity one, and each singleton trace has multiplicity zero.

**Definition 1.7 (Pair-only column).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.colPairOnly`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.colPairOnly` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

On the selected column all three two-element vertical traces occur with multiplicity one, and each singleton trace has multiplicity zero.

**Definition 1.8 (Row count).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Rcount`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Rcount` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Count the pair-only rows.

**Definition 1.9 (Column count).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Scount`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Scount` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Count the pair-only columns.

**Definition 1.10 (Singleton traces).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Acount`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Acount` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Sum the multiplicities of the boxes with two singleton sides.

**Theorem 1.11 (White's crossing inequality).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.lemmaC`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.lemmaC` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

For any exact planar double cover, the product of the pair-only row and column counts is at most twice the number of singleton boxes, with multiplicities.

**Definition 1.12 (Color representative).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.pick`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.pick` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Choose a color from a nonempty finite set, with default two for the empty set.

**Definition 1.13 (Code a side).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.sideCode`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.sideCode` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Encode a singleton by its unique color and a pair by its omitted color.

**Theorem 1.14 (Membership preserved).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.memb_sideCode`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.memb_sideCode` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

For a nonempty proper side its encoding gives exactly its original color membership.

**Definition 1.15 (Point in a coordinate plane).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Change a baseline six-dimensional point at coordinate i to x, then at coordinate j to y.

**Theorem 1.16 (First varying coordinate).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug_apply_left`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug_apply_left` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

When the varying coordinates differ, the point has first varying color x.

**Theorem 1.17 (Second varying coordinate).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug_apply_right`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug_apply_right` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

When the varying coordinates differ, the point has second varying color y.

**Theorem 1.18 (Fixed coordinates).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug_apply_other`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug_apply_other` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Outside both varying coordinates the point agrees with the baseline.

**Definition 1.19 (Plane trace multiplicities).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.traceM`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.traceM` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Count the box occurrences with each pair of side codes whose fixed-coordinate sides contain the baseline.

**Theorem 1.20 (Exact plane restriction).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.traceM_isExactDC`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.traceM_isExactDC` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Restricting an exact double cover to a plane with distinct varying axes gives an exact planar double cover.

**Definition 1.21 (Axis pairs).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.axisPairs`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.axisPairs` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Select pairs of axes i and j with i less than j.

**Definition 1.22 (Baseline section).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.planeSection`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.planeSection` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Choose exactly the baselines that are zero at the two varying axes.

**Theorem 1.23 (Ordered representatives of axis pairs).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.card_lt_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.card_lt_pairs` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

The number of pairs of elements of a finite set of axes with first axis less than second is its cardinality choose two.

**Theorem 1.24 (Total planar singleton traces).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plane_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plane_count` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

For every indexed box family, the sum of the singleton-trace counts over all coordinate planes equals the sum of (6 minus k) choose two times 2 to the power k over its boxes.

## References

- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Acount`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.IsExactDC`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Rcount`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Scount`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.Side`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.axisPairs`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.card_lt_pairs`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.colPairOnly`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.lemmaC`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.memb`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.memb_sideCode`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.pick`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.planeSection`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plane_count`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug_apply_left`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug_apply_other`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.plug_apply_right`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.prm`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.rowPairOnly`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.sideCode`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.sng`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.traceM`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity.traceM_isExactDC`
- Dependency: [D5/S3/Combinatorics/TernaryDoubleCover/BoxModel](BoxModel.md)
