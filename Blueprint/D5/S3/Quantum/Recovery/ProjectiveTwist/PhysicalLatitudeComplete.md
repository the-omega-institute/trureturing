# Original two-spinor rank obstruction on the narrow latitude shoulder

## Abstract

Original two-spinor rank obstruction on the narrow latitude shoulder.

**Theorem 1.1 (Exact measured dual slack).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.actual_dual_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.actual_dual_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a unit-diagonal companion with nonnegative first Fourier readout and positive scalar scale, the scaled excess above the existing quotient threshold equals the weighted nonpreferred diagonal readouts of the calibrated matrix plus a nonnegative companion debt. All readouts are taken on the original matrices.

**Theorem 1.2 (Fourier transform of the actual entrywise residual).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.original_transform_error`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.original_transform_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary t and nonzero scalar scale, the three-mode reference calibrated at the quotient threshold is supported in mode 1. The two-sided Fourier transform of the Schur-weighted original-companion error is the actual transformed calibrated Gram with the reference mode and threshold correction subtracted on their respective diagonals.

**Theorem 1.3 (Every actual two-row Gram has a three-mode Frobenius gap).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.actual_three_mode_frobenius`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.actual_three_mode_frobenius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the three reference eigenvalues are at least m>0, the squared Frobenius distance from that reference to the Gram of any two complex rows is at least m². A vector in the kernel of the two rows is constructed in the three retained Fourier modes, and the frozen quadratic Frobenius inequality bounds its measured error.

**Theorem 1.4 (Exact residual bounds rule out subquarter thresholds).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.original_residual_excludes_strip`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.original_residual_excludes_strip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On [419/2000,3/14], the stated dual identity with nonnegative companion debt, diagonal positivity, pairwise PSD bounds, trace and actual Fourier residual relation control the squared Frobenius distance from the entrywise Schur relation for the original-companion error. The lemma assumes the squared distance has lower bound (12/25)², contradicting the resulting upper bound whenever t≤1/4.

**Theorem 1.5 (Strict exclusion of every physical normalized two-spinor companion on the narrow shoulder).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_two_spinor_excludes_strip`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_two_spinor_excludes_strip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b in [419/2000,3/14], assume the two complex rows give a unit-diagonal companion and the actual calibrated Gram has nonnegative quadratic form on every complex vector. Then t>1/4. The dual identity, Schur correction, PSD bounds and rank obstruction are all obtained from these same rows and matrices.

**Theorem 1.6 (The actual lower shoulder reaches one quarter).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_two_spinor_excludes_extended_strip`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_two_spinor_excludes_extended_strip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an actual feasible companion with b in [419/2000,1/4], the narrow rank obstruction and the existing physical Fourier threshold together imply t>1/4.

**Theorem 1.7 (Strict subquarter exclusion across the full reflected latitude band).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_reflected_extended_strip`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_reflected_extended_strip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same actual normalized two-spinor feasibility predicate implies t>1/4 throughout b in [419/2000,1581/2000]. The certified lower shoulder, central antipodal bound, and exact physical reflection form one proof on the original Gram model.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.actual_dual_readout`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.actual_three_mode_frobenius`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.original_residual_excludes_strip`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.original_transform_error`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_reflected_extended_strip`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_two_spinor_excludes_extended_strip`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_two_spinor_excludes_strip`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/LatitudeQuotientThreshold](LatitudeQuotientThreshold.md)
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeReflection](PhysicalLatitudeReflection.md)
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin](PhysicalQuotientFourierMargin.md)
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap](PhysicalQuotientRankGap.md)
