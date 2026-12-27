# Trailing Windows at a First Periodic Deviation

## Abstract

A stopped word with a periodic prefix admits exact next-symbol decoding at and above a sharp trailing-window threshold.

**Definition 1.1 (Window at the current position).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.window`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.window` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The window contains the last k letters up to and including the current position, in chronological order. When fewer than k letters have arrived, it contains the whole prefix. A decoder sees the list and receives no position label.

**Definition 1.2 (Next symbol or stop).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.next`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.next` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The target is the next letter before the terminal position t and a distinguished stop value at t.

**Definition 1.3 (Cyclic reference word).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.phase`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.phase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cycle value is selected by the position modulo the positive period p.

**Theorem 1.4 (Exact minimum window length).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.exact_window`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.exact_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose all p phase symbols are distinct, p + 2 ≤ r ≤ t ≤ 2r − p, and the word equals the cycle at positions one through r. If r < t, position r + 1 is the first deviation. A single decoder works at every position from two through t exactly when k ≥ r − p + 1.

At k ≤ r − p, the windows ending at r − p and r are the same. The earlier next letter is the cyclic value for position r + 1. The later target is the deviation at r + 1 or the stop value when r = t.

At k ≥ r − p + 1, equally long windows at distinct positions must both have full length. Their starts lie within the periodic prefix. An equal first letter forces equal phase, so their starts are at least p positions apart. The later window must reach the first possible deviation. If it exists, the aligned position in the earlier window is still in the periodic prefix and prevents equality. If the word ends at r, the later window cannot reach past r. Thus every observed window identifies its position and determines its target.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.exact_window`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.next`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.phase`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding.window`
- Dependency: [D5/S3/ConceptDynamics/Restoration/TargetRecoveryCriterion](../../Restoration/TargetRecoveryCriterion.md)
