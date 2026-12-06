# The exact thermal threshold

## Abstract

Which positive window minimizes the coherence threshold in the equal-linewidth model?

**Definition 1.1 (Transmission).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.transmission`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.transmission` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A positive dimensionless transfer coefficient A gives power transmission A times x squared times exp(−x) over a window x in loaded linewidth units.

**Definition 1.2 (Received bath occupation).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.occupation`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.occupation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For positive bath weight B, a vacuum-prepared receiver accumulates B times (1−exp(−x)) when the source bath and the radiative input are in vacuum.

**Definition 1.3 (Required coherence squared).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.threshold`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.threshold` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply the received occupation by one plus that occupation minus transmission and divide by transmission.

**Theorem 1.4 (Strict convexity and the unique capped optimum).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.classification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all positive A and B the threshold is strictly convex on the positive half-line. On every convex set contained in that half-line, any two minimizing points coincide.

For every positive cutoff L the threshold attains its minimum at a point with 0 < x ≤ L. Strict convexity makes this point unique. A passive physical link uses parameters for which the transmission lies in [0,1].

The second derivative of the exponential quotient has a positive numerator. Its derivative reduces to exponential terms controlled by the zero endpoint and a positive derivative. A lower bound proportional to the reciprocal duration excludes a small interval near zero before applying compact minimization.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.classification`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.occupation`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.threshold`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.transmission`
