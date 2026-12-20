# Characteristic roots and gain bounds for weighted qubit blocks

## Abstract

Characteristic roots and gain bounds for weighted qubit blocks

**Theorem 1.1 (The characteristic roots of the weighted block have an exact radical).**

Lean statement: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_eigenvalues`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_eigenvalues` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative weights a and b and parameters r²+h²=1, the two displayed roots have the trace and determinant of the block. The roots have opposite weak signs, and the sum of their absolute values is the stated radical.

**Theorem 1.2 (The summed scalar score increases by at most h/2).**

Lean statement: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative site weights and h≥0, each block’s radical is between the absolute weight difference and that difference plus h times the total weight. When the weights sum to one over the finite set, the summed score gain is between zero and h/2.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_eigenvalues`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_gain`
