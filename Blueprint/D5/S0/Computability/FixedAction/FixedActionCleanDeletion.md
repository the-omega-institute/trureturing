# Actual fixed-receipt deletion and exact wheel marginal count rigidity

## Abstract

FixedActionCleanDeletion

**Theorem 1.1 (Actual fixed-receipt deletion).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.delete_valid`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.delete_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every arbitrary-predicate valid fixed-action protocol remains valid on injectively selected labels after deleting an arbitrary coordinate whose fixed local receipts are jointly attainable on every cross; the original paired answer is retained exactly.

**Definition 1.2 (Nine exact maximal clean symbol patterns).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.pattern`

*Formalization.* `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.pattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The canonical nine-symbol alphabet has one all-send pattern, four shared-bit patterns including double listen, and four ordinary wheel triangles.

**Theorem 1.3 (Every listed symbol pattern admits fixed receipts).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.pattern_clean`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.pattern_clean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All nine sets are clean, not only the traditional five standard patterns.

**Theorem 1.4 (Complete finite clean-deletion classification).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.clean_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.clean_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An arbitrary subset of the nine-symbol alphabet is clean exactly when contained in one of the listed patterns. The finite enumeration is kernel checked.

**Theorem 1.5 (Exactly nine maximal clean patterns).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.maximal_clean_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.maximal_clean_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The clean inclusion-maximal sets are exactly the listed nine distinct patterns.

**Theorem 1.6 (Actual action-table fixed-receipt classification).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.actual_clean_iff_pattern`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.actual_clean_iff_pattern` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an arbitrary finite selected label type and coordinate, fixed receipts attainable on all ordered crosses exist precisely when the actual canonical diagonal symbols lie in one of the nine patterns, including diagonal double listens.

**Theorem 1.7 (Actual clean-pattern restriction and shortening).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.pattern_delete`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.pattern_delete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A clean pattern fibre in an actual arbitrary-predicate valid protocol has a valid shortened protocol with the same cross answers. The reduction uses independent noise and does not replace arbitrary predicates by exact checks.

**Theorem 1.8 (Exact wheel marginal arithmetic).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.cycle_profile_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.cycle_profile_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The five equal doubled star counts and four triangle upper counts are equivalent to an integer weight vector encoding the four wheel five-cycles. This is count rigidity under the stated arithmetic premises, not a claim of realizing every profile.

**Theorem 1.9 (Missing-rim rigidity).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.absent_rim_profile`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.absent_rim_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a rim count vanishes, every other rim and both incident spokes have the full cycle multiplicity, with the opposite spokes absent.

**Theorem 1.10 (Actual symbol marginal cycle-count decomposition).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.marginal_cycle_profile`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.marginal_cycle_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite symbol assignment with no double listen and the specified doubled star equalities and triangle bounds, its actual symbol counts admit the integer cycle profile. The arbitrary-predicate capacities and near-61/62 global stability remain written results.

## References

- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.absent_rim_profile`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.actual_clean_iff_pattern`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.clean_iff`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.cycle_profile_iff`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.delete_valid`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.marginal_cycle_profile`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.maximal_clean_iff`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.pattern`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.pattern_clean`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionCleanDeletion.pattern_delete`
- Dependency: [D5/S0/Computability/FixedAction/FixedActionRelationClosure](FixedActionRelationClosure.md)
