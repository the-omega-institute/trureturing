# Complementary projection residuals and the quadratic infidelity bound

## Abstract

Complementary-state Hilbert-Schmidt projection residuals prove that rotated Petz fidelities are at most one and satisfy 1 - f_t <= (1 + t^2) (1 - f_0).

**Theorem 1.1 (Upper bound by one).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection.rotatedPetz_fidelity_le_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection.rotatedPetz_fidelity_le_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every trace-preserving Kraus family K, finite-dimensional density state sigma, and real t, the rotated Petz squared entanglement fidelity satisfies f_t <= 1, because f_t <= f_0 and 1 - f_0 equals a squared Hilbert-Schmidt projection residual.

**Theorem 1.2 (Universal quadratic infidelity bound for fixed rotations).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection.one_sub_rotatedPetz_le_one_add_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection.one_sub_rotatedPetz_le_one_add_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite-dimensional density state sigma, trace-preserving Kraus family K, and real t, 1 - f_t <= (1 + t^2) (1 - f_0), uniformly in all input, output, and Kraus dimensions. Forming the complementary Stinespring state tau_RE = X X* and applying rectangular Gram power transport expresses 1 - f_t as the squared Hilbert-Schmidt distance from tau_RE^(conj(rotExp t)) to the product subspace spanned by (R^T)^(conj(rotExp t)) tensor Y. At t = 0 this orthogonal projection K_0 is positive semidefinite, and applying the spectral Hilbert-Schmidt Lipschitz bound for x -> x^(1 - i t) to sqrt(tau_RE) and K_0 yields the factor 1 + t^2.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection.one_sub_rotatedPetz_le_one_add_sq`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection.rotatedPetz_fidelity_le_one`
- Dependency: [D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzChannel](RotatedPetzChannel.md)
