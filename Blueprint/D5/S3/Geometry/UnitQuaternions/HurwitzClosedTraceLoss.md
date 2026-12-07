# Trace loss in an average of native Hurwitz words

## Abstract

Positive averages of closed native words pay a trace deficit for retaining skew.

**Theorem 1.1 (Trace deficit bounds each retained skew coordinate).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzClosedTraceLoss.trace_loss_of_mean`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzClosedTraceLoss.trace_loss_of_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each word acts by repeated native quaternion conjugation on imaginary axes. Use an arbitrary finite list of words and nonnegative weights summing to one. For every coordinate of the mean matrix's axial skew vector, six times its absolute value is at most three minus the mean trace.

The existing word representation puts every term in one of the twelve signed cyclic frames. The identity has no deficit. A coordinate half-turn has deficit four and no skew. An order-three rotation has deficit three and every axial skew coordinate has absolute value one half. Linearity and the triangle inequality give the bound for the entire weighted word law.

For a normalized bilateral word fixing a registered base quaternion N, the equality aN = Nb identifies its tangent matrix in coordinates Ny with conjugation by the native right factor b. The closed-word comparison in the omega-unification book uses this representation.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzClosedTraceLoss.trace_loss_of_mean`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzComountedClick](HurwitzComountedClick.md)
