# One oriented triangle transports physical qubit phase data

## Abstract

One oriented triangle transports physical qubit phase data

**Theorem 1.1 (One maximal pivot and all pair probabilities give every ordered triangle).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.full_triangle_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.full_triangle_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The input consists of two actual families of normalized complex two-component spinors. Equal squared overlaps give equal real Bloch Gram matrices. A mixed three-by-three minor factors as sixteen times the product of the two imaginary Bargmann cycles. Therefore matching one oriented triangle with maximal principal minor supplies all the other imaginary parts; when the maximal minor vanishes the two families have real triangles. In both cases the frozen Pauli-projector Bargmann formula fixes the real parts from the pair table. This includes orthogonal pairs. At fixed pair data and a nonzero maximal pivot, determinant multiplication and the inequality between the squared principal determinants bound the absolute transport multiplier by one.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.full_triangle_readout`
- Dependency: [D5/S3/Quantum/Information/GroupInvariantPsi/C129QubitBargmann](../../Information/GroupInvariantPsi/C129QubitBargmann.md)
