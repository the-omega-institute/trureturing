# Exact Born-sector countermodel to edge-local parity

## Abstract

Exact Born-sector countermodel to edge-local parity

**Theorem 1.1 (All signed edge-local slacks are strict in the exact fixture).**

Lean statement: `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.allStrictSigned`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.allStrictSigned` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original strict signed slack theorem is preserved exactly and consumed by the joint rational Gram countermodel.

**Theorem 1.2 (Actual local rational Gram constraints do not imply matched null-line parity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.actual_fixture_local_not_matched`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.actual_fixture_local_not_matched` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal matrices have unit diagonal, sum three times identity, symmetry, nonnegative quadratic forms, nonzero null axes and unequal squared coordinates on every nonzero null vector. All six local signed slacks are strict simultaneously. The proof consumes exact orthogonality, positive Schur complements and finite coordinate separation; it is not a complex physical quartet witness.

**Definition 1.3 (Local signed Gram tests would force some matched null parity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchClaim`

*Formalization.* `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchClaim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The historical implication is stated on rational symmetric matrices with nonnegative quadratic forms, unit diagonal, sum three times identity, literal one-dimensional nullspaces and strict signed edge slacks. Its conclusion asks for a nonzero null vector with two matching squared coordinates.

**Theorem 1.4 (The exact rational Gram fixture refutes the local-to-matched implication).**

Lean statement: `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchRefuted`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchRefuted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit fixture satisfies the exact antecedents, including a one-dimensional nullspace in every sector, while every nonzero null line fails every matching pair. No full complex MU phase completion is asserted.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.actual_fixture_local_not_matched`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.allStrictSigned`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchClaim`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.localMatchRefuted`
