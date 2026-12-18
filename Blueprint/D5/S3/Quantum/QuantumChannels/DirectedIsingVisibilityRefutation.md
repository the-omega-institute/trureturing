# A binary observation separates the calibrated channel

## Abstract

Can fixed-direction classical feedback reach the signalling lower bound for every dephased two-qubit phase gate?

**Definition 1.1 (The two local path labels).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.Path`

*Formalization.* `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.Path` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each basis state records one binary path at Alice and one at Bob.

**Definition 1.2 (The two-qubit matrix).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.Joint`

*Formalization.* `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.Joint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The joint path basis indexes both rows and columns of a complex matrix.

**Definition 1.3 (A balanced product probe).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.balanced`

*Formalization.* `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.balanced` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both clocks start in the equal positive superposition of their two paths. Every matrix entry of this independent joint preparation equals one quarter.

**Definition 1.4 (The relative Ising phase).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.phase`

*Formalization.* `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.phase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Switching on the interaction multiplies even parity by (4+3i)/5 and odd parity by one. Its relative sine is 3/5.

**Definition 1.5 (A compulsory final dephasing).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.calibrated`

*Formalization.* `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.calibrated` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One of four equally weighted branches flips Alice’s phase, so her single-path coherence retains one half while Bob’s is preserved. The noisy interacting channel applies the relative unitary before this noise. The classical comparison applies the very same noise after its simulator.

**Definition 1.6 (Channel output).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.output`

*Formalization.* `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.output` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the completely positive map of the trace-preserving channel to the path matrix.

**Definition 1.7 (Phase-sensitive binary effect).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.effect`

*Formalization.* `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.effect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The detector projects onto a normalized vector with amplitude 1/2 on each even-parity path and (5−12i)/26 on each odd-parity path. Its Born probability may also be reconstructed with local Pauli settings XX, YZ and ZY.

**Theorem 1.8 (Three local Pauli settings).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.three_settings`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.three_settings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Four times the projector equals I + XX + (5/13)(XI + IX) − (12/13)(YZ + ZY). The two single-site means use the same XX trials.

**Definition 1.9 (Approximating the signalling floor).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.claim`

*Formalization.* `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anonymous (2026). *When can classical feedback reproduce a gravitational entanglement experiment?*. DOI: [10.5281/zenodo.24763416](https://doi.org/10.5281/zenodo.24763416). URL: <https://github.com/ipitchford/classical-feedback-gravity-phase-gate/blob/e570cbe5987db8bda52ea1996102e8c0675aac6f/manuscript.tex>.

*Commentary.*

The fixed-direction question following Proposition 6 in the December 3, 2026 manuscript asks when the bound is tight (doi:10.5281/zenodo.24763416). Here the bound is 3/20. We test a larger class of simulators whose output on the balanced product probe is separable before final noise. Every fixed-direction LOCC protocol satisfies this condition. The proposed approximation would reach the floor to every positive tolerance in this larger class.

**Theorem 1.10 (A strict operational gap).**

Lean statement: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/anonymous-2026-fixed-direction-ising-signalling-bound` (refuted) by `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"anonymous-2026-fixed-direction-ising-signalling-bound","declaration_gid":"D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Commentary.*

The target probability is 363/520. For product states the calibrated detector is linear in Bob’s Bloch vector. Its maximum for a given Alice coordinate is bounded using the Bloch ball and a completed square. Mixing leaves the probability at most 216/407. The binary effect lower-bounds the trace distance, and this product probe with a one-dimensional reference lower-bounds the finite half-diamond distance. Thus a fixed positive tolerance already rules out the proposed approximation.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.Joint`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.Path`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.balanced`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.calibrated`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.claim`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.effect`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.output`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.phase`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.result`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.three_settings`
- Dependency: [D5/S3/Quantum/Information/ActualPureQubitGeometry](../Information/ActualPureQubitGeometry.md)
- Dependency: [D5/S3/Quantum/Information/Pauli/PauliMatrix](../Information/Pauli/PauliMatrix.md)
- Dependency: [D5/S3/Quantum/Measurement/Auric/DiamondBounds](../Measurement/Auric/DiamondBounds.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/ReconstructionChannels](../ProcessReconstruction/ReconstructionChannels.md)
- Dependency: [D5/S3/Quantum/QuantumChannels/IptPptSquaredEquivalence](IptPptSquaredEquivalence.md)
