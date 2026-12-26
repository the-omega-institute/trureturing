# Literal persistent-color and finite flag bounds

## Abstract

Colored unsaturated flat face transport

**Theorem 1.1 (Stable flags preserve a literal truncation component color).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport.actual_flag_stable_block`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport.actual_flag_stable_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The marked flag update transfers the retained original edge flag and replaces the incoming wide edge with its opposite outgoing wide edge under the unsaturated input condition. On every nonempty count-stable block of the actual colored face-permutation run, one vertex color is never crossed; its protected truncation-component root stays constant over that block, using the literal checked path data. The interpretation for an actual lifted boundary component and the developed flat geometric switch is separate written mathematics.

**Theorem 1.2 (Conditional finite run length from the persistent-color bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport.actual_flag_run_length_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport.actual_flag_run_length_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every color-avoiding block of the actual finite unsaturated flag run has at most B switches, its total length is at most 2B+3. The hypotheses encode the literal face moves and the exact zero incoming-wide flag condition. The hyperbolic angular estimate furnishing such a bound, and the infinite-cover completeness and descent consequence, remain separate written proofs, not asserted as native here.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport.actual_flag_run_length_bound`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUnsaturatedFlagTransport.actual_flag_stable_block`
- Dependency: [D5/S3/Geometry/Hyperideal/CFMPConnectedMixedCapObstruction](../CFMPConnectedMixedCapObstruction.md)
