# Exact minimal coordinate face and original closed-box reduction

## Abstract

CategoricalBoundaryMinimalFace

This native geometric reduction supports the manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md), commit 23771bd61a1501a07417b6b58fd2fbfa4206306d, blob b890791a5d4d00434bfd409146262ebb3edcf174. Without assuming an exposing functional or preselected face, a free coordinate is defined by the existence of feasible points strictly above its lower bound and strictly below its upper bound. A finite average produces one strict relative-face witness simultaneously on precisely those coordinates. The remaining fixed coordinate values are integral and either zero or the upper cap. Restricting the literal matrix columns and subtracting the actual fixed baseline gives a strict real face residual. For every positive integral scale, bounded integer feasibility of the original closed box is exactly bounded feasibility on the free columns; upper and lower fixed entries are restored at their required scaled values. This includes zero caps and empty free sets. The separate period and determinant normalization are not assumptions in this reduction and are handled in the relative-face arithmetic module.

**Theorem 1.1 (Simultaneous exact strict witness on all free coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.strict_free_coordinate_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.strict_free_coordinate_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every free coordinate choose one feasible positive witness and one feasible below-cap witness. Average these finite tables with the initial table to obtain a feasible point strictly between both bounds at every free coordinate.

**Theorem 1.2 (Every genuinely fixed coordinate equals its integral baseline).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.faceBase_fixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.faceBase_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A coordinate without both strict witnesses is identically zero or identically its upper cap, with the zero-cap case handled directly.

**Theorem 1.3 (Literal integral baseline satisfies all caps).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.faceBase_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.faceBase_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every fixed value is zero or the integral upper bound, and all free baseline entries are zero.

**Theorem 1.4 (Actual strict real residual witness on literal free columns).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.face_residual_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.face_residual_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Partition the original multiplication sum into fixed and free columns; subtract the fixed integral baseline to obtain the residual equation and genuine strict free-coordinate witness.

**Theorem 1.5 (Exact bounded integer feasibility equivalence at every positive scale).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.face_scaled_box_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.face_scaled_box_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any scaled feasible table divided by its positive scale belongs to the original real fibre and hence fixes the nonfree entries. Restricting and extending by the scaled fixed baseline gives the two directions of exact closed-box feasibility.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.faceBase_bounds`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.faceBase_fixed`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.face_residual_strict`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.face_scaled_box_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.strict_free_coordinate_witness`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalOwnLatticeKernel](CategoricalOwnLatticeKernel.md)
