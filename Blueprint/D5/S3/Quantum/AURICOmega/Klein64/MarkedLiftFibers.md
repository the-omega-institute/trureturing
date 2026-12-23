# Lifts of marked Klein64 gate classes

## Abstract

A marked projective class has zero, two, or four signed simultaneous-conjugacy classes above it.

**Theorem 1.1 (Lifting projective simultaneous-conjugacy classes).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/MarkedLiftFibers.marked_lift_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/MarkedLiftFibers.marked_lift_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep the ordered vertical and horizontal generators of a native Klein64 gate pair. Forget their two independent signs to pass from a signed simultaneous-conjugacy class to a projective one. When the change of frame is orientation-preserving, twelve projective classes have a lift. There are two classes with no lift, two with two signed lifts, and ten with four signed lifts. When either orientation of frame is allowed, nine classes have a lift. The counts at zero, two, and four are two, two, and seven.

The forgetful map takes each signed solution to the same ordered gate pair regarded projectively. A signed conjugacy witness also witnesses a projective conjugacy. The signed normal form records the sign of the throat rotor and the sign of the horizontal gate. Projectively the first reduces modulo the central sign and the second disappears. The proof checks that this is exactly the map induced between the two existing orbit classifications, then counts every fiber on their finite class keys.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/MarkedLiftFibers.marked_lift_fibers`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits](../Klein64ProjectiveMarkedOrbits.md)
