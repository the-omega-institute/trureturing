# The actual spinor complement and its rank-two Bell cap

## Abstract

The actual spinor complement and its rank-two Bell cap

**Theorem 1.1 (The actual complement of four spinor pairs becomes the literal Pauli operator).**

Lean statement: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pair each original spinor with the determinant-one spin flip of the other. In the charge-one normalization, the single-site terms cancel exactly. Multiplying the actual complement by six leaves twice the identity plus the two-site correlation from the same spinors.

**Theorem 1.2 (Actual complement positivity bounds two literal singular modes).**

Lean statement: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A genuine two-mode expression with mutually orthogonal unit axes on each site makes the two Pauli tensors commute and square to identity. Their traces and product trace vanish, so the common negative-axis projector has nonzero trace. Its quadratic test yields the cap without an assumed eigenvector or an independent spectral positivity surrogate. Extraction of actual axes from a real singular-value decomposition stays outside this theorem.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap`
