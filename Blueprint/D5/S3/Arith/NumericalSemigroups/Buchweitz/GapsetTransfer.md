# From a fringe and interval to a numerical-semigroup gapset

## Abstract

Reflection realizes a fringe and interval as a depth-two gapset and computes its signed excess.

**Definition 1.1 (The signed Buchweitz excess).**

$$\left(\beta_{G}\right)\left(n\right) = \left|nG\right| - \left(2 \cdot n - 1\right) \cdot \left(\left|G\right| - 1\right)$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.beta` (`✓ std3`).

*Citation.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

For a finite set G of natural numbers, nG contains the sums of exactly n elements of G with repetition allowed. The count is a cardinality and the excess arithmetic is in the integers. Definition 1.1 uses n ≥ 1. [Definition 1.1](https://arxiv.org/pdf/2011.09187v2#page=2)

**Definition 1.2 (Positive support from index two).**

$$\mathcal{B}\left(G\right) = \{n \mid 2 \le n \land 0 < \left(\beta_{G}\right)\left(n\right)\}$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.buchweitzSet` (`✓ std3`).

*Citation.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

The original threshold is at least one, which is strict positivity for an integer. [Notation 1.2](https://arxiv.org/pdf/2011.09187v2#page=2)

**Definition 1.3 (The truncated iterated sumset).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.truncatedFringe`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.truncatedFringe` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set F and natural numbers L and n, keep precisely the members of nF strictly below L.

**Definition 1.4 (Reflection after adjoining an interval).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedGapset`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedGapset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Adjoin the natural interval [L,D] to F and map each element x to D+1−x by natural subtraction.

**Definition 1.5 (The boundary of the initial gap interval).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.gapBoundary`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.gapBoundary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The boundary is D+2−L, with natural subtraction.

**Theorem 1.6 (Exact sumset cardinality).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.card_nsmul_reflectedGapset`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.card_nsmul_reflectedGapset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose F contains 0, every member of F lies below L, D ≥ 2L−1 and n ≥ 1. The size of n times the reflected gapset equals the size of the truncated nF plus nD+1−L.

Before reflection, sums using an interval point fill [L,nD], disjoint from the sums below L. Reflection sends the corresponding sums x to n(D+1)−x and preserves their count.

**Definition 1.7 (The additive submonoid of nongaps).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedSemigroup`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedSemigroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

When all members of F lie below L and D ≥ 2L−1, the carrier is the complement in the naturals of the reflected gapset. Zero belongs to it. Every positive nongap is at least D+2−L, so the sum of two positive nongaps exceeds D+1.

**Theorem 1.8 (The gapset is the full complement).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedGapset_eq_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedGapset_eq_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every fringe point is below L and D ≥ 2L−1, the reflected finite set is exactly the complement of the reflected additive submonoid.

**Theorem 1.9 (Least multiplicity and conductor).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedSemigroup_depth_two`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedSemigroup_depth_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume 0 belongs to F, every point of F lies below L, D ≥ 2L−1 and L−1 is absent from F. The least positive nongap is m=D+2−L. The least index from which every integer belongs to the submonoid is c=D+2. The natural quotient (c+m−1)/m equals two.

**Theorem 1.10 (Exact signed excess at positive orders).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.beta_reflectedGapset_construction`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.beta_reflectedGapset_construction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If 0 belongs to F and every point of F is below L, take any natural d ≥ 1 and set D=L+(L+d)−2. For every n ≥ 1 the signed excess of the reflected gapset equals the truncated nF cardinality minus (|F|−1) minus (d+2·(|F|−1))·(n−1). The subtraction in this identity is in the integers.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.beta`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.beta_reflectedGapset_construction`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.buchweitzSet`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.card_nsmul_reflectedGapset`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.gapBoundary`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedGapset`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedGapset_eq_complement`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedSemigroup`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.reflectedSemigroup_depth_two`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer.truncatedFringe`
