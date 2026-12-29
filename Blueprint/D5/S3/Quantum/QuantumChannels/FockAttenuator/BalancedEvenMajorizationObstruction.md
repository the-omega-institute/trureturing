# Universal vacuum-majorization obstruction for positive even balanced Fock attenuators

## Abstract

A single fixed two-photon superposition strictly beats the vacuum Ky Fan 2-sum for every positive even balanced Fock attenuator.

For every positive even environment occupation n = 2k (k >= 1) at balanced transmissivity 1/2, the vacuum output of the Fock attenuator in `D5/L/QuantumStates/vanherstraeten2024nongaussian` has binomial spectrum with central weight b = C(2k, k) / 2^(2k) and adjacent ratio r = k / (k + 1), giving Ky Fan 2-sum b(1 + r).

Evaluating the actual infinite-dimensional attenuator operator on the fixed normalized two-photon superposition (3|0> + |2>) / sqrt(10) and testing against the orthonormal pair |k> and (|k - 1> - |k + 1>) / sqrt(2) yields a trace over that two-dimensional subspace exceeding b(1 + r) by at least b / 40 > 0 for every k >= 1. Consequently, the vacuum output fails to majorize the output produced by this fixed pure input at every positive even occupation.

**Definition 1.1 (Fixed two-photon superposition input).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.obstructionInput`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.obstructionInput` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zacharie Van Herstraeten; Saikat Guha; Nicolas J. Cerf (2024). *Classical capacity of quantum non-Gaussian attenuator and amplifier channels*. DOI: [10.1142/S0219749924400033](https://doi.org/10.1142/S0219749924400033). URL: <https://arxiv.org/abs/2312.15623v2>.

*Commentary.*

The normalized Fock state (3|0> + |2>) / sqrt(10) in the completed Bargmann Fock space.

**Definition 1.2 (Central Fock probe vector).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.probeOne`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.probeOne` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zacharie Van Herstraeten; Saikat Guha; Nicolas J. Cerf (2024). *Classical capacity of quantum non-Gaussian attenuator and amplifier channels*. DOI: [10.1142/S0219749924400033](https://doi.org/10.1142/S0219749924400033). URL: <https://arxiv.org/abs/2312.15623v2>.

*Commentary.*

The occupation eigenstate |k> in the completed Fock space.

**Definition 1.3 (Antisymmetric adjacent Fock probe vector).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.probeTwo`

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.probeTwo` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zacharie Van Herstraeten; Saikat Guha; Nicolas J. Cerf (2024). *Classical capacity of quantum non-Gaussian attenuator and amplifier channels*. DOI: [10.1142/S0219749924400033](https://doi.org/10.1142/S0219749924400033). URL: <https://arxiv.org/abs/2312.15623v2>.

*Commentary.*

The normalized antisymmetric superposition (|k - 1> - |k + 1>) / sqrt(2) orthogonal to |k> for every k >= 1.

**Theorem 1.4 (Unit norm of the two-photon superposition).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.obstructionInput_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.obstructionInput_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zacharie Van Herstraeten; Saikat Guha; Nicolas J. Cerf (2024). *Classical capacity of quantum non-Gaussian attenuator and amplifier channels*. DOI: [10.1142/S0219749924400033](https://doi.org/10.1142/S0219749924400033). URL: <https://arxiv.org/abs/2312.15623v2>.

*Commentary.*

The fixed input vector (3|0> + |2>) / sqrt(10) has unit norm in the completed Fock space.

**Theorem 1.5 (Orthonormality of the two-dimensional test frame).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.probe_orthonormal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.probe_orthonormal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zacharie Van Herstraeten; Saikat Guha; Nicolas J. Cerf (2024). *Classical capacity of quantum non-Gaussian attenuator and amplifier channels*. DOI: [10.1142/S0219749924400033](https://doi.org/10.1142/S0219749924400033). URL: <https://arxiv.org/abs/2312.15623v2>.

*Commentary.*

For every k >= 1, probeOne k and probeTwo k are unit vectors with zero inner product.

**Theorem 1.6 (Upper bound on the vacuum output Ky Fan 2-sum).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.balanced_even_vacuum_kyfan2_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.balanced_even_vacuum_kyfan2_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zacharie Van Herstraeten; Saikat Guha; Nicolas J. Cerf (2024). *Classical capacity of quantum non-Gaussian attenuator and amplifier channels*. DOI: [10.1142/S0219749924400033](https://doi.org/10.1142/S0219749924400033). URL: <https://arxiv.org/abs/2312.15623v2>.

*Commentary.*

For every k >= 1 and every orthonormal pair u1, u2 in the completed Fock space, the sum of expectation values of the balanced 2k-photon vacuum output on u1 and u2 is at most b(1 + r), where b = C(2k, k) / 2^(2k) and r = k / (k + 1).

**Theorem 1.7 (Strict excess of the two-photon output over the vacuum Ky Fan 2-sum).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.balanced_even_obstruction_kyfan2_gt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.balanced_even_obstruction_kyfan2_gt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zacharie Van Herstraeten; Saikat Guha; Nicolas J. Cerf (2024). *Classical capacity of quantum non-Gaussian attenuator and amplifier channels*. DOI: [10.1142/S0219749924400033](https://doi.org/10.1142/S0219749924400033). URL: <https://arxiv.org/abs/2312.15623v2>.

*Commentary.*

For every k >= 1, the sum of expectation values of the balanced 2k-photon attenuator output at obstructionInput on probeOne k and probeTwo k is at least b(1 + r) + b / 40, strictly exceeding b(1 + r).

**Theorem 1.8 (Universal strict Ky Fan 2-sum separation across all positive even occupations).**

Lean statement: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.balanced_even_strict_kyfan2_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.balanced_even_strict_kyfan2_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zacharie Van Herstraeten; Saikat Guha; Nicolas J. Cerf (2024). *Classical capacity of quantum non-Gaussian attenuator and amplifier channels*. DOI: [10.1142/S0219749924400033](https://doi.org/10.1142/S0219749924400033). URL: <https://arxiv.org/abs/2312.15623v2>.

*Commentary.*

For every k >= 1 and every orthonormal pair u1, u2 in the completed Fock space, the two-dimensional expectation sum of the vacuum output on u1, u2 is strictly less than that of the obstructionInput output on probeOne k, probeTwo k.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.balanced_even_obstruction_kyfan2_gt`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.balanced_even_strict_kyfan2_separation`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.balanced_even_vacuum_kyfan2_le`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.obstructionInput`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.obstructionInput_norm`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.probeOne`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.probeTwo`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction.probe_orthonormal`
- Dependency: [D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedAttainment](BalancedAttainment.md)
- Dependency: [D5/S3/Quantum/QuantumChannels/FockAttenuator/OccupationCoefficients](OccupationCoefficients.md)
