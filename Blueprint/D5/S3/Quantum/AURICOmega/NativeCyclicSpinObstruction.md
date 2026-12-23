# A cyclic obstruction for native spin lifts

## Abstract

The right-axis lifts of one native six-cycle retain its signed spin after composition.

**Theorem 1.1 (The two octant gates realize the reference lift).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction.native_word`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction.native_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compose addresses 30030 and 6006 in that order. The left rotors multiply to the coordinate quaternion i and the right rotors multiply to the square of the positive octant rotor.

**Theorem 1.2 (The sixth iterate negates the spinor for every right-axis correction).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction.sixth_iterate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction.sixth_iterate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the iterated two-sided action using associativity. The sixth left power is minus one, and the conjugated sixth right power is one for each of the eight coordinate units.

**Theorem 1.3 (The six-cycle has no multiplicative section in the lift family).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction.no_cyclic_section`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction.no_cyclic_section` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A representation of the cyclic quotient sends its generator to a map with identity sixth iterate. Every lift in the specified right-axis family negates the input after six steps, and these two maps differ at the unit spinor.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction.native_word`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction.no_cyclic_section`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction.sixth_iterate`
