# Physical affine Y-projection obstruction

## Abstract

KramersAffineYObstruction

**Theorem 1.1 (Literal three-row complex Fourier equality forces affine component collinearity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction.flatPair_line`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction.flatPair_line` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual two normalized nonconstant Fourier magnitudes of a complex row give the protected affine line determinant zero. This is consumed by the relative physical geometry proof.

**Theorem 1.2 (Scaled physical incident mean and covariance identity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction.actual_mean_covariance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction.actual_mean_covariance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal scaled quaternion row norm and all incident component Fourier magnitudes imply the exact harmonic and normalized covariance identity M+2Cab=C squared. No arbitrary scalar moment relation is postulated.

**Theorem 1.3 (Equal-offset actual relative quaternion rows have noncollinear Y projections).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction.actual_equal_offset_Y_noncollinear`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction.actual_equal_offset_Y_noncollinear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual scaled physical quaternion incidences with full normalized component Fourier magnitudes, equal intermediate offsets, unequal strict covariance magnitudes and distinct relative unit rows cannot have their relative Y projection affinely collinear, even off the origin. The proof computes the literal relative quaternion product, derives physical component line determinants and uses the exact mean-covariance invariant. The full frame-to-normalized-chart gauge and exclusion of equal covariance magnitudes are separate written results, not hidden claims of unrestricted MUB6 formalization.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction.actual_equal_offset_Y_noncollinear`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction.actual_mean_covariance`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction.flatPair_line`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal](KramersProportionalReciprocal.md)
