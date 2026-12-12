# Trace bounds from a directed row and column

## Abstract

Directed entries of a real rotation control its trace.

**Theorem 1.1 (A rotation trace bound from symmetric and skew parts).**

Lean statement: `D5/S3/Geometry/Rotations/SO3DirectedTrace.trace_le_of_directed_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/SO3DirectedTrace.trace_le_of_directed_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Remove the pivot entry from the first row and column. Bound their symmetric half-sum norm below by a positive u and their skew half-difference norm above by the absolute value of v. For a nonnegative w with w squared at least one minus u squared, set q to half of one plus w times the square of v over u. The trace of the special orthogonal matrix is at most (3q − 1)/(1 + q).

**Theorem 1.2 (The absolute trace bound transfers through a polar error).**

Lean statement: `D5/S3/Geometry/Rotations/SO3DirectedTrace.abs_trace_ge_of_polar_error`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/SO3DirectedTrace.abs_trace_ge_of_polar_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the same directed square bounds for an orthogonal matrix O. If the trace of M differs from the trace of O by at most e in absolute value, the absolute trace of M is at least (1 − 3q)/(1 + q) − e. Multiplication by the determinant of O makes the factor special orthogonal and preserves the directed squares and absolute trace.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/SO3DirectedTrace.abs_trace_ge_of_polar_error`
- Truth anchor: `D5/S3/Geometry/Rotations/SO3DirectedTrace.trace_le_of_directed_sq`
