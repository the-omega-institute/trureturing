# Fixed-row translation rigidity for unshifted DDM attachments

## Abstract

When can the same directed cycle rows be attached at different base orders?

For a fixed cyclic offset table, adding the base order to each one-based label leaves every predecessor-minus-successor weight unchanged. Its signed sum is affine in the order: the coefficient counts the vertices in that signed class and the constant term sums their offsets.

**Theorem 1.1 (Signed sums are affine in the base order).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.sideSum_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.sideSum_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equality concerns the actual WeightedSum signed offset classes.

**Definition 1.2 (Translation-stable rows).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.StableRows`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.StableRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At every nonzero participating magnitude, the opposite signs have equal counts and equal unshifted offset sums. The row labeling and magnitude count are retained.

**Theorem 1.3 (Two different feasible orders force stability).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.stable_of_two_orders`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.stable_of_two_orders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the two affine balances. The nonzero order difference forces the signed count difference to vanish; the remaining offset-sum difference is then zero.

**Theorem 1.4 (Stable rows work at each fitting order).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.cycleLabelAt_of_stable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.cycleLabelAt_of_stable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The order must contain every actual weight magnitude. No relabeling of the rows takes place.

**Theorem 1.5 (Exact two-order criterion).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.stable_iff_two_orders`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.stable_iff_two_orders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of the number and length of cycles bounds every magnitude. It supplies two distinct fitting orders for stable rows. The finite-arithmetic argument strengthens the existing forward translation implication by giving its converse.

**Theorem 1.6 (Two literal weighted graph attachments force stability).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.stable_of_two_attachments`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.stable_of_two_attachments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the existing theorem connecting the arithmetic row condition to the actual unshifted graph weighted sum on any consecutively labeled DDM base.

**Theorem 1.7 (Stable rows attach to every fitting labeled DDM base).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.attachment_of_stable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.attachment_of_stable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This applies to the fixed-row request; it does not decide which different rows may work for different base orders, nor the eventual minimal cycle length.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.StableRows`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.attachment_of_stable`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.cycleLabelAt_of_stable`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.sideSum_affine`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.stable_iff_two_orders`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.stable_of_two_attachments`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.stable_of_two_orders`
