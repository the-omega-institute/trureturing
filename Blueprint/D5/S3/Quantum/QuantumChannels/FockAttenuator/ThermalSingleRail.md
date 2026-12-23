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

Let eta be the power transmission in [0,1], n the nonnegative received vacuum occupation, and v the real input coherence amplitude with |v| at most one. For every natural index m, the corresponding block has a negative direction exactly when m=0 or n>0, and n(1+n-eta)+eta m(1-v²)<v² eta.

For each natural k, the direct sum of the blocks indexed 0 through k has a negative direction exactly when n(1+n-eta)<v² eta. The block determinant has a nonnegative prefactor times an affine expression in m with nonnegative slope. At zero received noise the prefactor vanishes at positive m. A test vector supported at m=0 attains the full window criterion.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.classification`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.coefficients`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.quadratic`
