# A controlled involution with a mixed clock

## Abstract

When does a radar record leave a mixed clock entangled with two paths?

**Definition 1.1 (The path and clock state).**

Lean statement: `D5/S3/Quantum/Entanglement/MixedClockInvolution.joint`

*Formalization.* `D5/S3/Quantum/Entanglement/MixedClockInvolution.joint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Start from balanced paths and a common clock state A. One path acts by the identity and the other by the self-adjoint unitary U. The surviving real visibility t multiplies the off-diagonal blocks AU and UA. The factor one half gives unit trace for a density matrix A. A path phase absorbs the phase of a complex radar overlap. With two nonzero path populations, invertible local diagonal filtering reduces the problem to the balanced representative. For an initially mixed path register, t also includes its normalized initial coherence.

**Theorem 1.2 (The exact visibility test).**

Lean statement: `D5/S3/Quantum/Entanglement/MixedClockInvolution.ppt_separable_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/MixedClockInvolution.ppt_separable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite clock dimension, any positive A and any visibility from zero through one, the state has positive path partial transpose exactly when A minus t UAU is positive. The same inequality is necessary and sufficient for path–clock separability. Compressing the actual path partial transpose with the block row (I,−U) gives this difference. Conversely, six positive tensor products using the two Z, two X and two Y path projections sum to the joint operator. Their clock factors are congruences of A or of the positive difference. The weights remain finite at t=1 and every step admits a singular clock. The 2015 result of Roszak and Cywiński covers the pure initial path endpoint. Strzałka et al., arXiv 2610.36936, section IV study mixed path qubits under general dephasing evolutions. The involution assumption fixes the clock family for the exact result here.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/MixedClockInvolution.joint`
- Truth anchor: `D5/S3/Quantum/Entanglement/MixedClockInvolution.ppt_separable_iff`
