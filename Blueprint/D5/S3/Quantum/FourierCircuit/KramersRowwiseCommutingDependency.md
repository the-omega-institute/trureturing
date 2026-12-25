# Exact rowwise commuting diagonal affine dependency

## Abstract

Rank-two transverse correlations force dependency in rowwise commuting relative diagonal frames

**Theorem 1.1 (Nonzero real cyclic coefficient sequences share one common ratio).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRowwiseCommutingDependency.actual_cyclic_rank_two_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRowwiseCommutingDependency.actual_cyclic_rank_two_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two actual cyclic weighted correlations with two independent complex columns force their real cyclic products to share the same ratios. Cancellation of the three nonzero coefficients forces one constant ratio on all three rows, without any positivity assumption.

**Theorem 1.2 (Actual transverse autocorrelations force rowwise affine quaternionic dependency).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRowwiseCommutingDependency.actual_rowwise_commuting_affine_dependency`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRowwiseCommutingDependency.actual_rowwise_commuting_affine_dependency` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal scaled transverse autocorrelations of U,V and the relative imaginary coefficient of U-star V satisfy the common-ratio theorem. Their real scalar and imaginary quaternionic coordinates then obey V equals R U minus Q, with exact nonzero REAL constants. For the actual dephased Fourier packet frames this makes every common-index triple of the three external bases dependent, as established by the written frame assembly. This excludes the rank-two transverse rowwise commuting subfamily in the all-independent branch, not the remaining collinear-correlation or arbitrary noncommuting Kramers quartets.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRowwiseCommutingDependency.actual_cyclic_rank_two_ratio`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRowwiseCommutingDependency.actual_rowwise_commuting_affine_dependency`
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionComparisonModel](../AURICOmega/QuaternionComparisonModel.md)
