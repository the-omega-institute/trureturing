# Independent angle targets from a preconditioned shared-length Jacobian

## Abstract

Independent angle targets from a preconditioned shared-length Jacobian

**Theorem 1.1 (The absolute row sum bounds the operator on the coordinate max norm).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.row_norm_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.row_norm_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A matrix row acts as a scalar derivative. Summing the absolute coefficient bounds leaves the individual row budgets intact.

**Theorem 1.2 (Independent target widths yield a coordinatewise support bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.target_box_row_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.target_box_row_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The preconditioned offset on each row is controlled by the absolute row with each entry weighted by the corresponding original target width.

**Theorem 1.3 (A rowwise contractive Newton map realizes a parallelotope of target angles).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.target_range_parallelotope`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.target_range_parallelotope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinatewise derivative and displacement budgets make a preconditioned Newton residual a self-map and contraction on the closed coordinate ball. Lean proves existence and uniqueness there. The separate exact outward interval computation supplies geometric hypotheses for the fixed 160-cell carrier; the attachment is not an end-to-end Lean result.

**Theorem 1.4 (Inverse stability is measured in the preconditioned target norm).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.inverse_stability`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.inverse_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtracting the two Newton residuals gives an inverse error bound in the actual preconditioned target difference. The independent geometric replay certifies all 25 target widths of 7/10000 radians or eight high-degree widths of 3/25 radians with the other 17 widths of 1/4000 radians; it does not settle general CFMP.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.inverse_stability`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.row_norm_bound`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.target_box_row_bound`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAngleTargetParallelotope.target_range_parallelotope`
