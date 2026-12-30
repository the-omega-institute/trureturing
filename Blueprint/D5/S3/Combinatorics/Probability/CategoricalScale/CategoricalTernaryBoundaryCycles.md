# Literal ternary cycle realization of the joint boundary conductor

## Abstract

CategoricalTernaryBoundaryCycles

The manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md, blob b890791a5d4d00434bfd409146262ebb3edcf174, commit 23771bd61a1501a07417b6b58fd2fbfa4206306d). Its actual ternary labels are realized by finite occurrence blocks on an alternating even cycle, with fixed first and second vertex marginals. The two nondefault third margins record independently prescribed nonnegative integer coin coefficients. The exact specialized five-column target reduces to the original boundary coin recurrence. This module proves literal cycle paths; it does not assume first-two connectedness between distinct cycles.

**Theorem 1.1 (Exact first named third margin).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.local_third_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.local_third_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count each occurrence of label one using the explicit finite block equivalence.

**Theorem 1.2 (Exact second named third margin).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.local_third_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.local_third_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count each occurrence of label two using its independent occurrence block.

**Theorem 1.3 (Exact local default margin).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.local_third_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.local_third_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count the remaining default cells and their signed cycle values.

**Theorem 1.4 (Literal dependent finite marginal decomposition).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.dependent_sigma_marginal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.dependent_sigma_marginal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extract a single actual cycle from the dependent sum of the occurrence carriers.

**Theorem 1.5 (Cycle values characterized by the owner marginals).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_target_repr`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_target_repr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reuse the existing literal cycle rigidity result and recover the alternating parameter from the designated anchor.

**Theorem 1.6 (Construct actual integer target tables).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_target_table`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_target_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both named third margins are exactly the two nonnegative coin rows plus the baseline.

**Theorem 1.7 (Exact arbitrary two-row coin realization).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_actual_box_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_actual_box_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative actual integer entries are equivalent to the bounded coin parameters and their two linear readouts.

**Theorem 1.8 (Five-column sharp target equivalence).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_actual_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_actual_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Specialize the occurrence counts to the actual five-column boundary matrix.

**Theorem 1.9 (Necessary exact scale period).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transport the native bounded coin condition to the literal owner target.

**Theorem 1.10 (Sharp normalized feasible tail).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transport the exact conductor tail to actual categorical tables.

**Theorem 1.11 (Actual last missing allowed scale).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_last_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_last_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit allowed scale immediately below the normalized conductor has no nonnegative table when the stated coefficient is at least three.

**Theorem 1.12 (Default margin recovered exactly).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_default_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_default_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two named margins and the first-two owner totals determine the remaining raw margin.

**Theorem 1.13 (First-two path within each actual cycle).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_two_cycle_anchor_path`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_two_cycle_anchor_path` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Path through adjacent alternating cycle cells uses only first or second owner equality.

**Theorem 1.14 (Signed unit target exists).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_signed_target`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_signed_target` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual reduced integer matrix is surjective, so the named third targets have an actual signed representative.

**Theorem 1.15 (Every actual cycle owner target is positive).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_owner_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_owner_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both vertex owner classes and all three third categories have strictly positive unit target values.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.dependent_sigma_marginal`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.local_third_one`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.local_third_two`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.local_third_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_actual_box_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_actual_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_last_gap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_owner_positive`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_period`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_signed_target`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_boundary_tail`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_default_margin`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_target_repr`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_target_table`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles.ternary_two_cycle_anchor_path`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor](../CategoricalBoundarySharpConductor.md)
