# When two projective cuts have a single-cut readout

## Abstract

Composition of unread projective cuts

Each cut is a complete projective measurement with its outcome discarded. The underlying map is the sum of the compressions by the port projections. The classification and eight-mode example are requested in https://github.com/the-omega-institute/trureturing-requests/issues/1389.

**Theorem 1.1 (Pure rays within one port).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.ray_of_port`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.ray_of_port` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A ray in the range of the selected idempotent port is fixed by the unread sum. That port reproduces its rank-one matrix. The other self-adjoint ports annihilate it by orthogonality to the selected port.

**Theorem 1.2 (Single-cut realizability).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_cut_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_cut_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the composite equals one projective cut on density states, every pure ray in each of its port ranges is fixed by both component cuts. The Hilbert–Schmidt orthogonal decompositions force both fixed-point identities. The two original families preserve each such ray, so their projectors commute there. The port ranges span the whole space. In the other direction, the products of commuting port projections form a realizing measurement.

**Theorem 1.3 (Equality of canonical quantum channels).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_quantum_channel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_quantum_channel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A complete projector family supplies finite Kraus operators. Its canonical completely positive trace-preserving map acts by the same Lüders sum on every matrix. The composite equals the unread channel of some complete projective measurement exactly when the two original families commute pairwise.

**Theorem 1.4 (The nonzero product ports).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.nonzero_joint_realizes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.nonzero_joint_realizes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying one projector from each cut gives a complete family when the projectors commute. Products that vanish contribute zero to the resolution of the identity and to the compressed matrix sum. Removing them gives exactly the nonzero ports of the realizing cut.

**Theorem 1.5 (Nonzero projectors are uniquely determined).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.every_realizing_port`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.every_realizing_port` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the range of any realizing port, each competing port sends every vector to a scalar multiple of itself. Linearity makes the action a single scalar on the range. Idempotence gives zero or one. Applying the argument in both directions matches the nonzero realizing ports bijectively to the nonzero product ports.

**Theorem 1.6 (The eight-mode Walsh experiment).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.walsh_eight_channel_and_choi`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.walsh_eight_channel_and_choi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

First the coordinate cut keeps the diagonal. Each column of the normalized eight-mode Walsh matrix has squared entry modulus one eighth, so the subsequent Walsh cut sends every matrix X to tr(X) I/8. The Choi matrix of the composition is I/8 in dimension 64. Every one of the 64 ordered branches has squared Hilbert–Schmidt norm one eighth, and distinct branches are orthogonal.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.every_realizing_port`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.nonzero_joint_realizes`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.ray_of_port`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_cut_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.single_quantum_channel_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.walsh_eight_channel_and_choi`
- Dependency: [D5/S3/Observer/Conditioning/UnreadStateOrthogonalProjection](../../../Observer/Conditioning/UnreadStateOrthogonalProjection.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausChannel](../../Foundation/FiniteKrausChannel.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannel](../../Foundation/FiniteStateChannel.md)
- Dependency: [D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination](FlatBasisDephasingDiscrimination.md)
