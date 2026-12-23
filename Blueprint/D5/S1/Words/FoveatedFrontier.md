# Finite focused frontiers and exact re-centering

## Abstract

Each full leaf projects to its first peripheral branch or to the focal leaf.

**Theorem 1.1 (Counting the frontier and the full tree).**

Lean statement: `D5/S1/Words/FoveatedFrontier.frontier_card`

*Proof.* Machine-checked in Lean as `D5/S1/Words/FoveatedFrontier.frontier_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each depth contributes one slot for every child other than the focus child. The focal leaf contributes one further slot. The full words choose one child independently at each depth.

**Theorem 1.2 (The entire matching word reaches the focal leaf).**

Lean statement: `D5/S1/Words/FoveatedFrontier.projection_focus_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Words/FoveatedFrontier.projection_focus_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A word projects to the focus exactly when every coordinate agrees with the focus path.

**Theorem 1.3 (The matching prefix and first divergence determine the summary).**

Lean statement: `D5/S1/Words/FoveatedFrontier.projection_peripheral_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Words/FoveatedFrontier.projection_peripheral_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A peripheral branch at depth d with child c represents exactly the words that agree with the focus before d and take child c at d. The projection chooses the least index where the two words differ.

**Theorem 1.4 (Every summary is reached by an actual full word).**

Lean statement: `D5/S1/Words/FoveatedFrontier.projection_surjective`

*Proof.* Machine-checked in Lean as `D5/S1/Words/FoveatedFrontier.projection_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The focus word reaches the focal summary. A peripheral summary is reached by changing the focus at its selected depth to its selected child.

**Theorem 1.5 (The focal fiber has one word).**

Lean statement: `D5/S1/Words/FoveatedFrontier.focus_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S1/Words/FoveatedFrontier.focus_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The projection characterization makes the focal fiber a singleton.

**Theorem 1.6 (The unread suffix parametrizes each peripheral fiber).**

Lean statement: `D5/S1/Words/FoveatedFrontier.peripheral_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S1/Words/FoveatedFrontier.peripheral_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Read the coordinates after the first divergence. To invert that operation, put back the matching focus prefix and the selected differing child. The number of choices is the alphabet size to the length of that suffix.

**Theorem 1.7 (An alphabet of q plus one children realizes qK plus one summaries at depth K).**

Lean statement: `D5/S1/Words/FoveatedFrontier.projection_range_card`

*Proof.* Machine-checked in Lean as `D5/S1/Words/FoveatedFrontier.projection_range_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The realized summaries are in bijection with the entire frontier. The first-divergence partition therefore attains the frontier count.

**Theorem 1.8 (The XOR chart sends the focus to the aperture).**

Lean statement: `D5/S1/Words/FoveatedFrontier.recenter_focus`

*Proof.* Machine-checked in Lean as `D5/S1/Words/FoveatedFrontier.recenter_focus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

XOR with the difference between source and aperture twice is the identity. At the source, the two source words cancel and leave the aperture.

## References

- Truth anchor: `D5/S1/Words/FoveatedFrontier.focus_fiber_card`
- Truth anchor: `D5/S1/Words/FoveatedFrontier.frontier_card`
- Truth anchor: `D5/S1/Words/FoveatedFrontier.peripheral_fiber_card`
- Truth anchor: `D5/S1/Words/FoveatedFrontier.projection_focus_iff`
- Truth anchor: `D5/S1/Words/FoveatedFrontier.projection_peripheral_iff`
- Truth anchor: `D5/S1/Words/FoveatedFrontier.projection_range_card`
- Truth anchor: `D5/S1/Words/FoveatedFrontier.projection_surjective`
- Truth anchor: `D5/S1/Words/FoveatedFrontier.recenter_focus`
