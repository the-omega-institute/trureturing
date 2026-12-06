# Resolved occupation measurement

## Abstract

Does attenuation and thermal noise preserve reference coherence in the vacuum and one-quantum encoding?

**Definition 1.1 (Population and coherence of one block).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.coefficients`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.coefficients` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

After partial transpose in the reference qubit, pair reference zero at occupation m+1 with reference one at occupation m. Scale every block by twice the amplifier gain. The two real diagonals derive from the vacuum and one-quantum inputs. The off-diagonal coefficient retains the calibrated input coherence.

**Definition 1.2 (An adjacent occupation block).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.quadratic`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.quadratic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The three coefficients define a real symmetric quadratic form. The expectation of a complex vector is the sum of the forms on its real and imaginary parts.

**Theorem 1.3 (Threshold in every finite window).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.classification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let eta be the power transmission, n the added received vacuum occupation, and visibility a signed real coherence amplitude of modulus at most one. A finite collection of adjacent occupation blocks starting at m=0 has a negative direction exactly when visibility squared times eta exceeds n times (1+n-eta).

The determinant of each block is a nonnegative prefactor times a linear expression in m. Its slope is nonnegative when the input visibility has modulus at most one. At zero added occupation the prefactor vanishes at positive m. The lowest block therefore detects negativity of any such window.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.classification`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.coefficients`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.quadratic`
