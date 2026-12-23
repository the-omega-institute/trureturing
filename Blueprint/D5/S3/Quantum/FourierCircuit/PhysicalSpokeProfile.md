# Physical common-C3 spoke profiles

## Abstract

Physical common-C3 spoke profiles

**Theorem 1.1 (An original relative determinant-one matrix row uses one shared phase and character difference).**

Lean statement: `D5/S3/Quantum/FourierCircuit/PhysicalSpokeProfile.original_row_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/PhysicalSpokeProfile.original_row_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the original conjugate-transpose product of two spoke sector matrices. After detaching the distinct harmless prefactors, both upper entries have the same remaining vertex phase ratio and character ratio. The reduction preserves both cyclic flatness equations and each sector's squared profile. No equality of the two spoke profiles is assumed.

**Theorem 1.2 (A balanced triangle cannot occur in the common sector-determinant gauge).**

Lean statement: `D5/S3/Quantum/FourierCircuit/PhysicalSpokeProfile.physical_balanced_triangle_exclusion`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/PhysicalSpokeProfile.physical_balanced_triangle_exclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with the actual two normalized sector matrices relative to an anchor and the original product for the third transition. If all its sector readouts and both spoke profiles are balanced, the four rescaled spoke arrays have nontrivial cubic product classes. Balanced physical overlap forces the two reduced row products to have one common coefficient pattern, making the two required classes incompatible. This excludes the balanced triangle, not arbitrary common-C3 frames or MUB6.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/PhysicalSpokeProfile.original_row_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/PhysicalSpokeProfile.physical_balanced_triangle_exclusion`
