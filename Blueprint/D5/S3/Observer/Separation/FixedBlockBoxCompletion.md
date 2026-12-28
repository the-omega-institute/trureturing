# Cofactor capacity, forced axis, and observed-corner criteria

## Abstract

Exact fixed-block completion on a Cartesian missing box

**Theorem 1.1 (Independent admissible axis colors exactly characterize completion).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_compatible_iff_admissible`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_compatible_iff_admissible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A tuple is observed when some coordinate lies outside its hole-coordinate set. Equal-code coordinate values must have equal partial cofactors on contexts with another outside coordinate, and two outside coordinate values must also have equal full cofactors. These local requirements suffice globally: compare two observed tuples of equal code by first installing an outside coordinate of the target, then replacing all remaining coordinates while maintaining that outside witness. This path proves observed fibre constancy and gives an outer table.

**Theorem 1.2 (The exact required capacity is outside full types plus unmatched inside partial types).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_compatible_iff_axis_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_compatible_iff_axis_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Along each axis count distinct complete outside cofactors and distinct inside partial restrictions not attained by any outside cofactor. Their sum is the number of required class tags. Every admissible code must distinguish these tags: two complete types differ on full contexts, two new partial types differ on observed contexts, and a new partial type cannot share a complete type. Conversely assign outside values their full tags, matched inside values any compatible full tag, and unmatched inside values their own partial tags. All axes fit their capacities precisely when a total compatible realization exists. The output type may be infinite.

**Theorem 1.3 (A saturated matched partial type must collide with an outside code).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.forced_outside_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoxCompletion.forced_outside_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the sum of required tags equals an axis capacity, the injection from representative tags to colors is surjective. If a target partial restriction is represented outside, its color cannot be occupied by an unmatched inside tag, because their partial restrictions differ. It therefore shares a color with an outside representative having the same observed partial restriction. This is the exact local source of forced-label constraints.

**Theorem 1.4 (A forced-axis match supplies precisely the local candidate-label condition).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.axis_point_safe_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoxCompletion.axis_point_safe_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given sufficient total axis capacity and a coordinate of a missing point, a slack axis can reserve a fresh color for that coordinate. An unmatched inside partial type already has an inside-only class tag. Otherwise the saturated matched axis can select an outside cofactor with the required missing label. An equal outside code then carries that entire full cofactor. These constructions prove both directions of the exact point-safe color criterion.

**Theorem 1.5 (The exact compatible label set at a prescribed missing point).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_label_iff_forced_axes`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_label_iff_forced_axes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a point inside the Cartesian hole, a proposed label has a compatible total realization exactly when every axis can hold its outside full and new partial tags and every forced axis has a matching outside cofactor whose single-coordinate replacement of that point has the proposed observed label. Independent point-safe colors combine globally because every observed tuple sharing the missing point's code shares the code of an observed coordinate replacement that already carries the required label. The theorem concerns one individually prescribed missing point, not joint arbitrary prescriptions at several missing points.

**Theorem 1.6 (Feasible data without a forced axis admit every label at the specified point).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_no_forced_all_labels`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_no_forced_all_labels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When all per-axis capacities suffice and no axis is saturated with an outside-matched partial type at the point, the candidate-label constraints are vacuous. Every proposed output value has an actual compatible total completion, independently of the number of other points missing in the box.

**Theorem 1.7 (Two forced axes identify the proposed label as an observed opposite corner).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_two_forced_corner`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_two_forced_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A compatible label supplies a matching outside cofactor along each of two distinct forced axes. Once one axis is changed to its outside value, the partial match along the other compares two observed points. The two adjacent outside replacements therefore agree with their common double replacement, which is observed. The certificate is valid for any Cartesian missing box.

**Theorem 1.8 (Two forced axes make the set of compatible labels empty or a singleton).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_two_forced_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_two_forced_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare any two compatible labels using an outside cofactor match for the first on one forced axis and an outside match for the second on the other forced axis. The observed rectangle identity equates their candidate labels. If the Cartesian puncture is infeasible the set is empty; otherwise two forced axes guarantee a unique compatible label. No claim is made for non-Cartesian missing sets.

## References

- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.axis_point_safe_iff`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_compatible_iff_admissible`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_compatible_iff_axis_capacity`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_label_iff_forced_axes`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_no_forced_all_labels`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_two_forced_corner`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.box_two_forced_unique`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoxCompletion.forced_outside_collision`
- Dependency: [D5/S3/Observer/Separation/FixedBlockSliceCapacity](FixedBlockSliceCapacity.md)
