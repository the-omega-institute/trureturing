# Actual Stirling observed graph and indispensable degree

## Abstract

StirlingObservedPathMatrix

The finite full graph contains every edge of every actual Stirling word. The literal prefix count and occupied state suffice to prove every accepted stitched path is again actual Stirling. The observed nonnegative integral matrix fibre therefore contains exactly two vectors for the repeated maximal-skip readout, and every connecting lattice move set contains their signed difference of exact degree four-m.

**Theorem 1.1 (Exact finite enumeration of literal Stirling words).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.stirlingWords_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.stirlingWords_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact finite enumeration of literal Stirling words against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.2 (Exact full literal graph edge set).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.allEdges_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.allEdges_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact full literal graph edge set against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.3 (Actual Stirling word gives accepted path).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.wordPath_accepted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.wordPath_accepted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual Stirling word gives accepted path against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.4 (Literal next state determined by state and preference).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.state_next_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.state_next_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal next state determined by state and preference against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.5 (Literal displacement determined by state and preference).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.state_dis_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.state_dis_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal displacement determined by state and preference against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.6 (Stitched path reproduces all prefix states).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_state`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Stitched path reproduces all prefix states against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.7 (Stitched path reproduces literal observation).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Stitched path reproduces literal observation against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.8 (Stitched word regenerates every actual edge).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_edge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Stitched word regenerates every actual edge against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.9 (Open label strict-order constraint).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.open_label_less`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.open_label_less` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Open label strict-order constraint against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.10 (Local open-label constraint of every literal edge).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.wordEdge_open_less`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.wordEdge_open_less` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Local open-label constraint of every literal edge against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.11 (Every full-graph accepted path is actual Stirling).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_stirling`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_stirling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every full-graph accepted path is actual Stirling against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.12 (Exact acceptance and literal Stirling correspondence).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.acceptedPath_iff_word`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.acceptedPath_iff_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact acceptance and literal Stirling correspondence against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.13 (Exact two-point full-graph nonnegative matrix fibre).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.actual_matrix_fibre_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.actual_matrix_fibre_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact two-point full-graph nonnegative matrix fibre against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.14 (Exact positive actual edge support).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.actual_positive_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.actual_positive_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact positive actual edge support against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.15 (Exact negative actual edge support).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.actual_negative_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.actual_negative_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact negative actual edge support against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.16 (Exact positive and negative move masses four-m).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.spanMove_degrees`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.spanMove_degrees` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact positive and negative move masses four-m against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.17 (Every connecting move set contains the actual signed move).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.indispensable_actual_move`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.indispensable_actual_move` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every connecting move set contains the actual signed move against the actual literal parking and full finite edge-flow matrix.

**Theorem 1.18 (Indispensable Markov move degree four-m).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.indispensable_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.indispensable_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Indispensable Markov move degree four-m against the actual literal parking and full finite edge-flow matrix.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.acceptedPath_iff_word`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.actual_matrix_fibre_exact`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.actual_negative_support`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.actual_positive_support`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.allEdges_mem`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.indispensable_actual_move`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.indispensable_degree`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.open_label_less`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_edge`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_readout`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_state`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.pathWord_stirling`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.spanMove_degrees`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.state_dis_eq`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.state_next_eq`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.stirlingWords_mem`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.wordEdge_open_less`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix.wordPath_accepted`
- Dependency: [D5/S3/Combinatorics/Parking/StirlingLayeredUnitFlow](StirlingLayeredUnitFlow.md)
- Dependency: [D5/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport](StirlingUnboundedSpanArcSupport.md)
- Dependency: [D5/S3/Combinatorics/Parking/StirlingUnboundedSpanInverse](StirlingUnboundedSpanInverse.md)
