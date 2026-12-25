# Sharp Sign Bounds on Triples and Quadruples

## Abstract

Two weightings of six labels can pass at most 31 of the 35 strict triple and quadruple tests. At most 42 of the 50 adjacent pairs outside a prescribed addition direction can pass both tests.

**Definition 1.1 (Strict sign test).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.Success`

*Formalization.* `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.Success` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On a triple the product of the two sums must be negative. On a quadruple it must be positive. A zero product fails either test.

**Definition 1.2 (Failures in one direction).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.missed`

*Formalization.* `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.missed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a label b, test the ten pairs consisting of a triple avoiding b and that triple with b adjoined. Count the pairs in which at least one sign test fails.

**Theorem 1.3 (Two upper bounds).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.success_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.success_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weights take values in a linearly ordered commutative ring. The bounds hold for every pair of weightings and every excluded addition label.

The failed sets contain an antichain of size at least four. If one label has sign pattern (≥0, <0) and another has (<0, ≥0), every triple outside them supplies a failure by keeping the triple or adjoining one of those labels. If one label has (≥0, ≥0) and another has (<0, <0), every outside pair supplies a failure by adjoining both labels and then keeping the quadruple or deleting one label. The outside subsets all have equal size in each construction, so failures chosen from different outside subsets are incomparable.

In the remaining sign configuration at least one weighting has a uniform weak sign. Swap the two weightings if needed and negate both if needed to make the first weighting nonnegative. If the other weighting has a nonpositive entry, each triple avoiding that entry supplies a failure on the triple or its extension by that entry. If the other weighting is everywhere positive, every triple fails. Each member of the resulting antichain is incident to at least two edges in the retained directions. No edge is incident to two members of the antichain.

**Theorem 1.4 (Directional failure inequalities).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.direction_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.direction_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any excluded label, the sum of the five remaining failure counts plus three times any one direction's failure count is at least eleven. The sum of two distinct direction counts is at least two.

When one direction has no failures, every other direction has at least three. The proof analyzes the signs of the weights at the label in the zero-failure direction. Summing triple faces constrains the signs of quadruples. When the two entries at the label have the same weak sign, take both nonnegative by simultaneous negation if needed. A successful triple through the label then contains the entire negative support of one weighting outside the label.

**Theorem 1.5 (Simultaneous attainment).**

Lean statement: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.simultaneous_sharpness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.simultaneous_sharpness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each excluded label, choose it and a second label as the two exceptional sites. Starting with constant weight two, lower the first weighting at the excluded site and the second weighting at the other site by seven. Raise the first weighting at the second site by two. Exactly the four triples avoiding both sites fail. The directional failure counts are four at the two sites and one at the other four labels, attaining both cardinal bounds and both directional inequalities.

## References

- Truth anchor: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.Success`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.direction_bounds`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.missed`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.simultaneous_sharpness`
- Truth anchor: `D5/S3/Combinatorics/SubsetSums/SignedSubsetBounds.success_bounds`
