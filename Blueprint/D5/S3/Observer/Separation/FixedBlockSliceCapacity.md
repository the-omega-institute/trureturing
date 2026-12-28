# Full-table slice counts and the complete set of compatible missing labels

## Abstract

Fixed-block cofactor capacities and exact one-hole completion

**Theorem 1.1 (Independent block capacities are exactly full cofactor counts).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.realizable_iff_slice_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockSliceCapacity.realizable_iff_slice_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite dependent Cartesian product with one reference tuple, and arbitrary natural-number capacities, a total table factors through independent block summaries of those capacities if and only if the number of distinct full cofactors along each axis does not exceed its capacity. Necessity identifies every cofactor from its summary code. Sufficiency assigns an injective code to the distinct cofactors, replaces coordinates one at a time to establish fibre constancy, and fills unused outer-code tuples arbitrarily. No finite output-type assumption is needed.

**Theorem 1.2 (The protected Boolean composition carrier is exactly the two-cofactor specialization).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.boolean_realizable_iff_two_slices`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockSliceCapacity.boolean_realizable_iff_two_slices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Using the equivalence between Boolean values and Fin 2, the existence predicate in the actual FixedBlockBoolean.evaluate and Realized interface is equivalent to the two-cofactor bound along every coordinate. This also applies to inactive and singleton blocks and empty index types; no active-support precondition is imposed. The classical full-table cofactor characterization is treated as a supplier to the partial-data result.

**Theorem 1.3 (A completed incomplete cofactor equals an observed one exactly on a literal match and its missing label).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.fill_slice_eq_iff_match`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockSliceCapacity.fill_slice_eq_iff_match` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a single omitted tuple and an alternative value of one coordinate. The completed cofactor at the omitted coordinate equals the fully observed cofactor at the alternative value exactly when all observed entries of the incomplete cofactor match and the proposed missing label equals the observed alternative-corner entry. The dummy value stored at the missing tuple does not enter the match test.

**Theorem 1.4 (The full compatible-label set is the intersection of exact per-axis tests).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.all_completions_eq_intersection`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockSliceCapacity.all_completions_eq_intersection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compatibility quantifies over total realizable tables agreeing with every observed tuple, with exactly one omitted tuple. Along each axis count the distinct fully observed cofactors. Overflow makes the axis set empty, slack permits every label, and equality at the capacity permits exactly the labels supplied by complete matching cofactors. The intersection of these sets is precisely the answer set, including incompatible observations, genuine ambiguity, and the vacuous empty-index intersection.

**Theorem 1.5 (Two matching axes make the three observed rectangle corners agree).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.matching_axes_corner`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockSliceCapacity.matching_axes_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two distinct coordinate axes with matching alternative cofactors identify three observed corners of a rectangular change from the missing tuple. Matching the first axis away from the hole equates one adjacent corner to the doubly changed corner; matching the second equates the other. The doubly changed point is proved distinct from the missing tuple. This equality uses only observed values, not any chosen completion.

**Theorem 1.6 (Two tight axes force a realizable missing label to an observed corner).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.two_tight_corner`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockSliceCapacity.two_tight_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two distinct axes each already attain their capacity among fully observed cofactors, a compatible proposed label must have a matching complete cofactor on each. Their rectangle identity proves that its value equals a directly observed double-replacement corner. The certificate does not presume uniqueness of the matching alternative coordinate values.

**Theorem 1.7 (The compatible-label set with two tight axes is empty or a singleton).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.two_tight_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockSliceCapacity.two_tight_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any two compatible candidate labels. The first supplies a matching observed cofactor along one tight axis and the second supplies one along the other. The rectangle identity equates their labels, proving uniqueness whenever a completion exists. This is a theorem about a specified fully punctured table, not the separate open sparse-sample problem or an assertion for multiple omitted points.

## References

- Truth anchor: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.all_completions_eq_intersection`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.boolean_realizable_iff_two_slices`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.fill_slice_eq_iff_match`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.matching_axes_corner`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.realizable_iff_slice_capacity`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.two_tight_corner`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockSliceCapacity.two_tight_unique`
