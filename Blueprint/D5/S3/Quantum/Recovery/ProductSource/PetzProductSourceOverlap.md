# Product-source ordinary Petz trace bound

## Abstract

Physical product-source Petz overlap

**Theorem 1.1 (The common purification factor controls the physical trace error).**

Lean statement: `D5/S3/Quantum/Recovery/ProductSource/PetzProductSourceOverlap.ordinaryPetz_trace_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProductSource/PetzProductSourceOverlap.ordinaryPetz_trace_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P and the joint reference sigma be positive semidefinite, with Tr P = 1 and retained marginal Q = Tr_E sigma. Assume Q and kappa are positive definite and Tr kappa = 1, and let tau = P tensor kappa. The Petz output rho_P is the canonical partialTracePetz action on P for reference sigma.

For z = Tr(tau sqrt(sigma) (Q tensor kappa)^(-1/2)), the bounds are ||tau - rho_P||_1^2 <= 4(1 - |z|^2) and |z| <= F_root(tau, rho_P). The comparison uses the trace norm and permits singular P and sigma.

This is the common physical purification step in Theory #111, Section 37, and Theory #112, Section 38. The former identifies z as a positive spectral average on the distinct-environment block family. The latter identifies its real part through the grouped Kirkwood-Dirac law.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProductSource/PetzProductSourceOverlap.ordinaryPetz_trace_bound`
- Dependency: [D5/S3/Quantum/Divergence/FannesRootFidelityHolevo](../../Divergence/FannesRootFidelityHolevo.md)
- Dependency: [D5/S3/Quantum/FixedPointProjection](../../FixedPointProjection.md)
- Dependency: [D5/S3/Quantum/Information/NMLWMeasuredFidelitySeparation](../../Information/NMLWMeasuredFidelitySeparation.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/PureDistance](../../ProcessReconstruction/PureDistance.md)
- Dependency: [D5/S3/Quantum/Recovery/BKMFlagRefinementPetz](../BKMFlagRefinementPetz.md)
- Dependency: [D5/S3/Quantum/Recovery/QubitActualResidualGeometry](../QubitActualResidualGeometry.md)
- Dependency: [D5/S3/Quantum/Recovery/SpectralTransposeRecovery](../SpectralTransposeRecovery.md)
