# All proper signed-axis continuations

## Abstract

All proper signed-axis continuations.

**Theorem 1.1 (Residual dimensions for all native rotations).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.all_native_residual_dimensions`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.all_native_residual_dimensions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation by a native rotation transports the residual kernel by a linear equivalence.

**Theorem 1.2 (Conditioning by native rotation class).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.native_condition_by_class`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.native_condition_by_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Signed-axis conjugation preserves the observed Frobenius energies. The squared condition number is infinite for the identity and both half-turn classes.

**Theorem 1.3 (Optimality of the quarter turn).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.quarter_turn_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.quarter_turn_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Among all proper cube continuations, a quarter turn minimizes the squared Frobenius condition number of the joint observation.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.all_native_residual_dimensions`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.native_condition_by_class`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.quarter_turn_optimal`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/OctantTraceFrame](../OctantTraceFrame.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Conditioning](Conditioning.md)
