# Full iid missing-set law and exact finite inverse

## Abstract

CouponIntersectionInverse

**Theorem 1.1 (Protected failure mass is an event readout of the actual full law).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_failure_is_full_law_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_failure_is_full_law_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full finite intersection law uses the same initial subset and iid atom intersection recursion as the protected missing-triple refutation. Its nonempty event gives exactly the protected scalar failure mass.

**Theorem 1.2 (Actual full intersection probability is normalized).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_full_law_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_full_law_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative normalized atom weights give a full nonnegative normalized law, including an empty intersection. This is the actual iid recursion, not the fixed-hidden-mask physical decoder.

**Theorem 1.3 (Exact finite containment-coordinate power).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_containment_power`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_containment_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every candidate contained subset, the full intersection law's containment coordinate is the kth power of the atom containment coordinate if the candidate is contained in the initial set, and zero otherwise. This is the standard finite commonality transform applied to the actual recursion.

**Theorem 1.4 (A single positive-horizon full intersection law identifies the input).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_full_intersection_identifies`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_full_intersection_identifies` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative power-root uniqueness and finite maximal-subset elimination prove exact injectivity of the actual full intersection probability transform. No scalar deadline-only inverse is claimed.

**Theorem 1.5 (Exact top-cardinality output atom power).**

Lean statement: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_top_layer_power`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_top_layer_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every occupied atom has cardinality b, then at every positive iid horizon the output mass at any b-set is the kth power of its original mass. No independent arbitrary missing-mask assumption is introduced.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_containment_power`
- Truth anchor: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_failure_is_full_law_readout`
- Truth anchor: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_full_intersection_identifies`
- Truth anchor: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_full_law_normalized`
- Truth anchor: `D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_top_layer_power`
- Dependency: [D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample](CouponMissingTripleCounterexample.md)
