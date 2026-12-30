# Asymmetric minimal-face Bloch endpoint nonextension

## Abstract

KramersMinimalFaceNonextension

**Theorem 1.1 (Actual endpoint Bloch projection gap).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.endpoint_projection_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.endpoint_projection_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For six literal unit vectors in three real components, Cauchy on the third vector and the sum of the first two gives a squared half-difference bound of twice one minus the midpoint edge parameter. No invertibility or spectral hypothesis is used.

**Theorem 1.2 (Asymmetric signed chord bounds obstruct the endpoints).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.asymmetric_projection_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.asymmetric_projection_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal endpoint projection inequality excludes all four sign choices for two positive chord magnitudes exceeding 581/1000 and below 67/200 respectively when the midpoint parameter is at least 97/100.

**Theorem 1.3 (Exact minimal-face variance roots contradict the projection gap).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.asymmetric_minimal_face_no_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.asymmetric_minimal_face_no_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the explicit midpoint determinant inequality, positive variance-root relations, and asymmetric shape chamber, the proof derives the strict small- and large-edge magnitude bounds by rational comparisons rather than approximation, then applies the endpoint projection obstruction.

**Theorem 1.4 (Physical rank-one midpoint gives the shape product gate).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.midpoint_shape_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.midpoint_shape_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For actual endpoint unit columns with midpoint cross entries minus uv, minus uw, minus vw, a weighted linear combination has nonnegative squared norm. Its average energy factors into a strictly positive factor and one minus the sum of pair products and twice the triple product of the squared shape parameters. This derives the necessary determinant gate directly.

**Theorem 1.5 (Actual endpoint unit columns cannot realize the asymmetric shape chamber).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.actual_asymmetric_minimal_face_no_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.actual_asymmetric_minimal_face_no_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The terminal theorem composes the derived physical midpoint gate with both explicit positive variance-root equations and signed endpoint differences. It excludes the full displayed asymmetric chamber r at most 1/3, t at least 3, rt at least 941/1000 (r=u², t=v²), any positive fourth deviation, and positive square-root-three parameter. Attachment of these moment relations to the minimal-anchor quaternionic frame tensor, and existence of the underlying triples, is established separately in written mathematics. No arbitrary complex fourth or unrestricted MUB6 conclusion is asserted.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.actual_asymmetric_minimal_face_no_extension`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.asymmetric_minimal_face_no_extension`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.asymmetric_projection_obstruction`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.endpoint_projection_gap`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalFaceNonextension.midpoint_shape_bound`
