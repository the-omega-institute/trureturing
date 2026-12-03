# Coordinate probe energies of a registered normal return

## Abstract

Three coordinate probes give the isotropic energy of a registered normal return.

**Theorem 1.1 (The coordinate probe energies are an explicit quadratic form).**

Lean statement: `D5/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy.coordinate_normal_probe_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy.coordinate_normal_probe_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The commutators with the first two imaginary coordinate units drop the corresponding parallel components. Their squared lengths sum to four times the imaginary coordinate energy with the third component counted twice.

**Theorem 1.2 (The same remainder determines the two- and three-probe energies).**

Lean statement: `D5/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy.registered_coordinate_normal_probe_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy.registered_coordinate_normal_probe_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the norm-scaled input from each registered ambient return. Each remaining quaternion is the product of the initial normal, the probe's commutator with the shared remainder, the conjugate right product, and the squared guard.

Multiplicativity of the squared norm extracts those scale factors. The sum for two probes weights the third imaginary coordinate twice. With all three probes each imaginary coordinate receives the same weight.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy.coordinate_normal_probe_energy`
- Truth anchor: `D5/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy.registered_coordinate_normal_probe_energy`
- Dependency: [D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn](RegisteredClosedNormalReturn.md)
