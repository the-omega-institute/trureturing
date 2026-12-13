# Axial phase crossing for cyclic qutrit tests

## Abstract

At coupling −4/21 the least normalized Choi pairing crosses zero as the prescribed axial kernel rotates.

**Theorem 1.1 (The unique zero in both Choi orientations).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritAxialPhaseCrossing.angle_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritAxialPhaseCrossing.angle_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Frobenius-unit tests annihilate the sector vector (1, 2 exp(iθ), 0, 0)/√5. The maximal sector score is the root in (1, 2) of the phase cubic. The least normalized physical pairing is positive below arccos(−4037/10752)/2, zero there, and negative above it on the closed arc from 0 to π/2. The same minimum applies to either orientation.

**Theorem 1.2 (A physical rank-three test attains the minimum).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritAxialPhaseCrossing.physical_rank_three_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritAxialPhaseCrossing.physical_rank_three_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex axial parameter of squared modulus four, a sector maximizer annihilates the prescribed vector. Conjugating the test by the canonical unitary frame gives a Frobenius-unit matrix of exact rank three whose normalized Choi pairing is the least pairing on that prescribed support. This attainment includes both endpoints and the zero of the pairing for either orientation.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritAxialPhaseCrossing.angle_crossing`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritAxialPhaseCrossing.physical_rank_three_attainment`
