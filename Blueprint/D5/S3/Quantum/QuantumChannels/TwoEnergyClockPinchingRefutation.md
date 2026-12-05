# Testing scalar pinching with a two-energy proper-time clock

## Abstract

Three occupied paths distinguish the complex coherence produced by a two-energy clock from positive scalar pinching.

**Definition 1.1 (Evolution along a path).**

Lean statement: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.pathPhase`

*Formalization.* `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.pathPhase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a level with angular frequency ω = E/ℏ, clock evolution over proper time τ gives phase −ωτ. A path phase θ shifts both clock levels by the same angle. Frequencies and elapsed times are independent inputs.

**Definition 1.2 (Clock-state overlaps).**

Lean statement: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.clockGram`

*Formalization.* `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.clockGram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Tracing out a clock with energy populations p and 1−p gives a weighted sum of two phase products, one for each energy. Relative phase scans on a pair of balanced paths read the complex overlap. The two-path interference rule is due to Zych, Costa, Pikovski and Brukner, equations (3)–(5) of arXiv:1105.4531. Here the same rule is applied to three paths.

**Definition 1.3 (Uniform pinching).**

Lean statement: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.pinchingGram`

*Formalization.* `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.pinchingGram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

When all three incident amplitudes are nonzero, divide each outgoing path coherence by its incident value. Scalar pinching preserves each diagonal multiplier at one and makes each off-diagonal multiplier 1−η.

**Definition 1.4 (Matching every complex pair coherence).**

Lean statement: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.claim`

*Formalization.* `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The proposed match allows any two frequencies, any clock populations from zero to one, three proper times and arbitrary path rephasing. A positive pinching rate would have to match the entire three-by-three matrix.

**Theorem 1.5 (A determinant obstruction).**

Lean statement: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The clock matrix is a sum of two outer products, so its determinant vanishes. The pinching determinant is η²(3−2η), strictly positive for 0<η≤1. The endpoint η=0 is attainable with equal proper times and equal path phases. The obstruction uses the full complex overlaps. Pairwise visibility magnitudes alone discard phase information.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.claim`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.clockGram`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.pathPhase`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.pinchingGram`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.result`
