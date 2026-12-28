# Constructive physical common Kramers phase criterion

## Abstract

KramersPhysicalPairGauge

The native algebra gives the precise normalized determinant-phase and common row-signature criterion for actual unit-modulus paired blocks. It allows arbitrary individual row and column ray rephases, canonicalizes their pair products, and constructs the actual imported quaternion components. It does not formalize the whole antiunitary ray-pair representation theorem, the cubic clock search, or a general MUB6 exclusion.

**Theorem 1.1 (family phase factorization).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.family_phase_gauge_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.family_phase_gauge_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplicative rank one for every unit phase matrix and equality of all normalized row signatures are equivalent to one common row phase and independently chosen column phases.

**Theorem 1.2 (physical block gauge criterion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.physical_block_gauge_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.physical_block_gauge_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The block Hadamard sign identity, phase rank one, and common row signature are exactly equivalent to a simultaneous actual complex block quaternion rephase.

**Theorem 1.3 (actual quaternion block attachment).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.actual_quaternion_block_attachment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.actual_quaternion_block_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The constructive witness uses the actual imported qOf, alpha and beta components, with the lower block entries exactly the required conjugates and quaternion squared norm two for the unnormalized physical entries.

**Theorem 1.4 (full ray phase gauge equivalence).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.full_ray_phase_gauge_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.full_ray_phase_gauge_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Arbitrary actual separate unit rephases of all four block ray positions reduce without mixing to their two pair-product phases.

**Theorem 1.5 (full ray phase criterion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.full_ray_phase_criterion`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.full_ray_phase_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full arbitrary actual ray-rephase criterion is exactly the three algebraic conditions, with finite pair partitions already chosen at the source level.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.actual_quaternion_block_attachment`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.family_phase_gauge_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.full_ray_phase_criterion`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.full_ray_phase_gauge_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge.physical_block_gauge_iff`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersSharedNormalIncidentBridge](KramersSharedNormalIncidentBridge.md)
