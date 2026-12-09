# Kinetic Gram preservation under scalar doublet rotation

## Abstract

Scalar rotation compensation is rigid for kinetic Gram preservation.

**Theorem 1.1 (Exact compensation preserves every jet pairing).**

Lean statement: `D5/S3/Geometry/Lorentz/ScalarRotationCompensation.scalar_rotation_compensation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ScalarRotationCompensation.scalar_rotation_compensation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a unit real rotation pair on a two-component scalar field. The derivative of the angle and the proposed compensation each have four real components. Each transformed kinetic pairing changes by two terms linear in their difference and one term quadratic in that difference.

Averaging the squared jet norm over opposite reference jets cancels the linear terms. The excess equals the squared field norm times the sum of squared angle-derivative mismatches. A unit stationary field determines this coefficient uniquely.

Preserving all kinetic pairings for every jet forces the compensation to equal the angle derivative in every axis. Exact compensation also suffices. The unit rotation pair is needed for the undisturbed kinetic scale.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/ScalarRotationCompensation.scalar_rotation_compensation`
