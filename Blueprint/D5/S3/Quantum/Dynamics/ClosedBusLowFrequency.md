# Low-frequency bound in orthonormal sine coordinates

## Abstract

How large can the force–displacement phase be for a closed harmonic response?

**Definition 1.1 (External force).**

Lean statement: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.force`

*Formalization.* `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.force` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For the normalized oscillator on the unit interval, the nth displacement coefficient aₙ gives force coefficient (r−n²)aₙ after division by π². Here r=(ωT/π)². The odd and even positive harmonics are held separately.

**Definition 1.2 (Force budget).**

Lean statement: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.energy`

*Formalization.* `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.energy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each finite truncation the sum of squared normalized force coefficients is the force energy in these spectral coordinates.

**Definition 1.3 (Symmetric phase readout).**

Lean statement: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.crossPhase`

*Formalization.* `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.crossPhase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the force of the first branch times the displacement of the second on each sine harmonic. The real diagonal multiplier makes this scalar symmetric in the two response sequences.

**Definition 1.4 (Endpoint closure).**

Lean statement: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.velocity`

*Formalization.* `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.velocity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The odd and even weighted coefficient sums both converge to zero. For a Fourier sine displacement with the corresponding endpoint derivative expansion, these two conditions enforce zero velocities at both endpoints. The displacement vanishes there already.

**Theorem 1.5 (Closed low-frequency response).**

Lean statement: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.closed_cross_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.closed_cross_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary real coefficient sequences with both velocity limits zero, suppose the force energy sums converge to A and B, and the force–displacement sum converges to P. In the full band 0 ≤ r ≤ 9/4 the inequality is 16P² ≤ AB. The leading harmonic in each parity is eliminated using closure. Positive telescoping weights and Cauchy–Schwarz control the remaining signed quadratic terms. Every finite approximation is closed by correcting its lowest harmonic; the correction tends to zero, allowing the two force energies and phase to pass to their specified limits. Polarization and real rescaling yield the geometric-mean bound, including zero energies. Relating a time-domain forcing to these coefficients by Parseval, restoring T²/π², and combining higher frequency bands belong to the separate time-domain argument.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.closed_cross_phase`
- Truth anchor: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.crossPhase`
- Truth anchor: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.energy`
- Truth anchor: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.force`
- Truth anchor: `D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.velocity`
