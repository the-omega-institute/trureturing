# Even full-weight Pauli algebra obstruction

## Abstract

EvenFullWeightPauliObstruction

The actual complex matrices of tensor Pauli strings on arbitrarily many qubits have a parity-sensitive transpose spin-flip action. The result supplies the algebraic obstruction in the even-output single-qubit branch of the arbitrary-unitary resource question asked by Roy and Gupta, arXiv:2609.28241v2, Section 6. The direct partial-trace bridge is verified on bit-string matrix entries, so the obstruction does not assume a Pauli basis expansion. The spectral and Choi reduction and the constructive finite-field sufficiency proof are separate written arguments. This module does not claim native verification of the full resource classification.

**Theorem 1.1 (Actual tensor matrix multiplication).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.tensor_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.tensor_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Represent tensor factors as matrix entries indexed by functions from the site set to the binary alphabet. Finite-product distributivity proves multiplication is factorwise.

**Theorem 1.2 (Spin-flip reverses multiplication).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.spinFlip_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.spinFlip_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual tensor Y matrix squares to the identity and ordinary transpose is complex-linear and reverses multiplication. Hence spin-flip is an anti-automorphism.

**Theorem 1.3 (Every even full-weight tensor Pauli is fixed).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fullPauli_fixed_even`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fullPauli_fixed_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each single-qubit X, Y, or Z contributes one minus sign under transpose spin-flip. The total sign is positive when the site count is even.

**Theorem 1.4 (The entire complex full-weight span is fixed).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fixed_of_fullPauliSpan`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fixed_of_fullPauliSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Linearity over complex scalars, including the imaginary unit, extends the fixedness identity to every finite linear combination of actual full-weight Pauli matrices.

**Theorem 1.5 (No nonzero logical Pauli triple in the even full-weight span).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.no_even_fullweight_logical_pauli`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.no_even_fullweight_logical_pauli` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying complex-linear spin-flip to the ordered logical Pauli product reverses its sign by anticommutation but preserves the imaginary scalar and every full-weight operator. The third logical operator must vanish, contradicting its square being the identity.

**Theorem 1.6 (Actual single-site zero partial traces force even spin parity).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fixed_of_zero_partial_traces`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fixed_of_zero_partial_traces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking a physical single-site partial trace means summing the two entries obtained by updating the row and column bit strings to the same value at that site. If these sums vanish, flipping any site where the row and column labels agree negates the corresponding matrix element. The sparse tensor-Y spin-flip contributes the complementary signs, so their total is positive at even site count. This proves fixedness directly on arbitrary matrices, without assuming a basis expansion.

**Theorem 1.7 (No logical Pauli triple with actual zero single-site traces).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.no_even_zero_partial_trace_logical_pauli`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.no_even_zero_partial_trace_logical_pauli` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an even number of qubits, three actual arbitrary complex matrices with zero partial trace over each individual site cannot obey the logical Pauli ordered product and anticommutation relations with third square equal to identity. This is the direct algebraic obstruction required by the written Choi eigenspace reduction.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fixed_of_fullPauliSpan`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fixed_of_zero_partial_traces`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.fullPauli_fixed_even`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.no_even_fullweight_logical_pauli`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.no_even_zero_partial_trace_logical_pauli`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.spinFlip_mul`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/EvenFullWeightPauliObstruction.tensor_mul`
