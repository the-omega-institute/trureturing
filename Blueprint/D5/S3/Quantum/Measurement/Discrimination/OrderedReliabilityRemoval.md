# Finite ordered reliability removal

## Abstract

Finite ordered reliability removal

**Theorem 1.1 (An exact-mean ordered block preserves residual call domination).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.remove_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.remove_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Outside the block endpoints its call equals the target atom's call. Between them the remaining source call is an exact chord, and the nonnegative remaining target call lies below its chord.

**Theorem 1.2 (An eligible bottom block preserves residual call domination).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.remove_bottom`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.remove_bottom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The removed calls vanish above the boundary. Below it the source residual grows at slope equal to the remaining mass, an upper bound for the target residual.

**Theorem 1.3 (The highest block cannot undershoot the target moment).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.top_block_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.top_block_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluate domination exactly at the lower boundary of the top block. The complement contributes zero and the top call is its moment minus the cut times mass.

**Theorem 1.4 (Explicit rational interpolation reaches the target moment).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.exact_segment_parameter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.exact_segment_parameter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An affine segment with bracketing values and nonzero slope needs only one division. Quantile-window enumeration and the global transport induction are not formalized in this module.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.exact_segment_parameter`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.remove_bottom`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.remove_exact`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.top_block_budget`
