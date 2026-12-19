# Noncommuting Bloch marginals near the physical Hadamard kernel frame

## Abstract

Noncommuting Bloch marginals near the physical Hadamard kernel frame

**Theorem 1.1 (The two signed Heron constraints give the sharp coordinate bound).**

Lean statement: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.sharp_Heron`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/NearHadamardBell.sharp_Heron` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three zero-sum physical site dots, the signed Heron inequalities force (x squared plus three) squared at most twelve. The extremal scalar pattern is a pair of opposite dots and a zero. The rational upper bound eleven sixteenths leaves room for frame error.

**Theorem 1.2 (Two raw diagonal deviations bound both signed shears).**

Lean statement: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.shear_from_raw_diagonals`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/NearHadamardBell.shear_from_raw_diagonals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the actual kernel frame the distinct kernels and the identity sum kill shears between the first three modes. The Hadamard readout of the two remaining shears contains both sign combinations. Actual raw unit diagonals bound these deviations through the row distance. The displayed lemma is the exact scalar inversion, not a diagonalization assumption.

**Theorem 1.3 (The two shared columns retain the signed shear correction).**

Lean statement: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.shared_pair_adapter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/NearHadamardBell.shared_pair_adapter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The checked expression converts the actual two-mode trace and the product of the two Gram determinants into the corrected squared nuclear norm. The bridge from physical factors to those trace and determinant hypotheses is supplied as ordinary mathematics.

**Theorem 1.4 (At least one sheared two-mode Bell cap must fail).**

Lean statement: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.robust_kernel_chart`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/NearHadamardBell.robust_kernel_chart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With row distance at most one eight-hundredth, the raw-to-proxy estimate and the signed Walsh readout give all nonkernel weights above nine sixteenths, and both normalized shears are bounded by one twenty-fourth. Among the three fourth-mode weights some pair has product at least one. This pair violates the actual cap, even when the Grams fail to commute. The matrix-geometry assembly is written; no near-Hadamard extraction or unrestricted MUB-six conclusion is claimed.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.robust_kernel_chart`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.shared_pair_adapter`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.sharp_Heron`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.shear_from_raw_diagonals`
