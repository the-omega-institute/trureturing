# Cofactor square and signed Pauli determinant

## Abstract

Cofactor square and signed Pauli determinant

**Theorem 1.1 (The literal Pauli square retains the oriented cofactor).**

Lean statement: `D5/S3/Quantum/FourierCircuit/PauliCofactor.pauli_square_cofactor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/PauliCofactor.pauli_square_cofactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In lexicographic two-qubit order and the same ordered X, Y, Z axes on both sides, the cofactor term is the cofactor matrix, not its transpose. The square is the norm term minus twice that Pauli tensor.

**Theorem 1.2 (The exact shifted determinant retains the determinant sign).**

Lean statement: `D5/S3/Quantum/FourierCircuit/PauliCofactor.shifted_det`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/PauliCofactor.shifted_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual four-dimensional determinant is a quartic with three potentially signed coefficients. Swapping the sign of the real three-by-three determinant need not preserve positivity, even at fixed singular values.

**Theorem 1.3 (The three coefficient tests characterize nonnegative real factors).**

Lean statement: `D5/S3/Quantum/FourierCircuit/PauliCofactor.split_gate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/PauliCofactor.split_gate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Once the real linear factors of the determinant are supplied, all their shifts are nonnegative exactly when the three coefficients are nonnegative. With zero determinant of the original real matrix, the test reduces to the two rank-two inequalities. This source does not formalize spectral factor extraction or classify all physical six-dimensional inputs.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/PauliCofactor.pauli_square_cofactor`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/PauliCofactor.shifted_det`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/PauliCofactor.split_gate`
