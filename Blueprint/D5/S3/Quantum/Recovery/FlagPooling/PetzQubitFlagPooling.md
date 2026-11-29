# Equality and trace-norm bounds for qubit flag pooling

## Abstract

For a finite qubit flag group, exact pooling is equivalent to proportional blocks or commutation with the likelihood, and the transverse covariance bounds the defect in trace norm.

For positive semidefinite qubit reference blocks Sⱼ in one finite classical flag group, let Δ be the recomputed ordinary Petz block minus the sum of the original recovered blocks, at the common Hermitian likelihood M = m₀I + m · σ. With the Bloch covariance C and its complement H = (Tr C)I₃ − C, the defect is Δ = (Hm) · σ/2 by the actual pooling identity. `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic.actual_pooling`

**Theorem 1.1 (Exact pooling at a fixed likelihood).**

Lean statement: `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPooling.actual_pooling_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPooling.actual_pooling_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The defect vanishes exactly when either every block is its trace fraction of the pooled block, or every block commutes with M. For positive total trace the first condition says that all nonzero blocks have the same normalized state. A zero-total-trace group consists entirely of zero blocks and satisfies the equality. When M is scalar, every block commutes with it and pooling is exact.

If the denominator gap vanishes, the normalized Bloch variance forces proportionality. If the gap is positive, zero defect forces the projections of the centered vectors and the pooled Bloch vector onto the plane perpendicular to m to vanish when m ≠ 0. The individual Bloch vectors are then parallel to m, which is the qubit commutation condition. These steps use the variance bound and covariance decomposition. `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic.denom_gap_ge_variance` `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic.covariance_decomposition`

**Theorem 1.2 (Two-sided bounds from covariance perpendicular to the likelihood).**

Lean statement: `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPooling.actual_pooling_norm_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPooling.actual_pooling_norm_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume m ≠ 0 and put n = ‖m‖, u = m/n, and c = Tr[(I₃ − uuᵀ)C] = uᵀHu. If d is the denominator of the pooled reference block and D the sum of individual denominators, the full trace norm satisfies n c ≤ ‖Δ‖₁ ≤ n √((d − D)c). For d > D, equivalently these estimates bound c between ‖Δ‖₁²/[n²(d − D)] and ‖Δ‖₁/n.

The trace norm of the traceless qubit defect is ‖Hm‖. Cauchy–Schwarz gives the lower bound from uᵀHu, and H² ≤ (d − D)H in the positive semidefinite order gives the upper bound. Thus, at nonzero m, the covariance perpendicular to u detects exactly whether recomputing the recovery changes the pooled block.

The equality cases and norm estimates follow the groupwise derivation in §15.1 of Ordinary Petz recovery under marginal-preserving noise and boundary testing. The matched statistical result and arbitrary coherent environments lie outside these declarations.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPooling.actual_pooling_norm_bounds`
- Truth anchor: `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPooling.actual_pooling_zero_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic.actual_pooling`
- Truth anchor: `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic.covariance_decomposition`
- Truth anchor: `D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic.denom_gap_ge_variance`
- Dependency: [D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic](PetzQubitFlagPoolingBasic.md)
