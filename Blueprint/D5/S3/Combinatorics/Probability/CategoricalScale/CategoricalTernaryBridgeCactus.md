# Literal connected ternary star-bridge cactus and exact scale fibre

## Abstract

CategoricalTernaryBridgeCactus

The manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md, blob b890791a5d4d00434bfd409146262ebb3edcf174, commit 23771bd61a1501a07417b6b58fd2fbfa4206306d). Take one root cycle and one literal bridge from its left anchor to each other cycle right anchor. The bridge third label is the default. For each nonroot cycle, its aggregate second-minus-first owner total is exactly its one incoming bridge count. Thus the target forces the bridges to equal the scale, and subtracting their actual contributions recovers the separate cycle margins. This is the original connected first-two graph, not connectivity created by a shared third owner.

**Theorem 1.1 (Exact coarsening of a finite categorical marginal).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.marginal_pushforward`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.marginal_pushforward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the actual fine-owner marginal over the deterministic coarse-owner fibre.

**Theorem 1.2 (Exact marginal across disjoint cell carriers).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.marginal_sum_carrier`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.marginal_sum_carrier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Separate the literal cycle and bridge contributions.

**Theorem 1.3 (Raw owner difference equals the actual bridge count).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_cycle_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_cycle_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each nonroot cycle, count the incoming bridge and cancel all same-cycle cell contributions.

**Theorem 1.4 (Actual bridge count is forced at every scale).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_forced`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_forced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare the aggregate actual target owner totals with the literal baseline.

**Theorem 1.5 (Exact raw target decomposition).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_target_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_target_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cycle target and all forced bridge counts are equivalent to the full raw target.

**Theorem 1.6 (Exact nonnegative categorical fibre).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_actual_box_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_actual_box_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lift actual bounded cycle coin parameters with the bridge value prescribed by the nonnegative scale.

**Theorem 1.7 (Exact signed raw zero fibre).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_zero_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_zero_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At zero scale each bridge is zero and each alternating cycle repeats its signed kernel parameter.

**Theorem 1.8 (Actual first-two owner graph is connected).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_first_two_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_first_two_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every cycle anchor is joined to the root by its literal bridge and all cycle cells by literal alternating paths.

**Theorem 1.9 (Exact entering bridge cut).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_cut_characterization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_cut_characterization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The only cell with second owner in a given nonroot cycle and first owner outside it is its designated bridge.

**Theorem 1.10 (No other outward crossing cell).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_no_outward_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_no_outward_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal star is directed only from the root first vertices to nonroot second vertices.

**Theorem 1.11 (Exact remaining raw default margin).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_default_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_default_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Add the forced bridge contributions to the determined cycle default count.

**Theorem 1.12 (All raw nonnegative cells obey the scale cap).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_nonnegative_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_nonnegative_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Opposite-sign anchors of each actual cycle have complementary counts and each bridge equals the scale.

**Theorem 1.13 (The raw star baseline scales linearly).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_baseline_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_baseline_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Check the literal baseline separately on cycle and bridge cells.

**Theorem 1.14 (Exact connected sharp five-column fibre).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_boundary_actual_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_boundary_actual_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal connected categorical target reduces to the native coin box at every nonnegative scale.

**Theorem 1.15 (Actual signed unit target).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_boundary_signed_target`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_boundary_signed_target` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extend the cycle signed unit target by a unit value on each literal bridge.

**Theorem 1.16 (Every literal raw owner target is positive).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_boundary_owner_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_boundary_owner_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each cycle owner target is already positive and every added bridge contributes a nonnegative unit value.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_actual_box_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_baseline_scale`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_boundary_actual_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_boundary_owner_positive`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_boundary_signed_target`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_cut_characterization`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_cycle_difference`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_default_margin`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_first_two_connected`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_forced`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_no_outward_crossing`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_nonnegative_cap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_target_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.bridge_zero_fibre`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.marginal_pushforward`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeCactus.marginal_sum_carrier`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBoundaryCycles](CategoricalTernaryBoundaryCycles.md)
