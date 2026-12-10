# Trace distance to pure states

## Abstract

Trace distance to pure states

**Theorem 1.1 (A scalar spectral cap bounds the distance to each pure state).**

Lean statement: `D5/S3/Quantum/Foundation/PureStateTraceDistance.scalar_upper_bound_forces_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/PureStateTraceDistance.scalar_upper_bound_forces_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive trace-one projector P is a pure state. If the density rho is bounded above by c times the identity, the two-outcome measurement of P gives a trace distance of at least 1 − c.

**Theorem 1.2 (A top eigenvector gives a nearest pure state).**

Lean statement: `D5/S3/Quantum/Foundation/PureStateTraceDistance.top_projection_minimizes_trace_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/PureStateTraceDistance.top_projection_minimizes_trace_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a projector onto a top eigenvector of a positive trace-one density matrix. The spectral remainder is positive and orthogonal to the projector. The distance to that projector is one minus the largest eigenvalue, which also bounds the distance to every pure state from below.

## References

- Truth anchor: `D5/S3/Quantum/Foundation/PureStateTraceDistance.scalar_upper_bound_forces_distance`
- Truth anchor: `D5/S3/Quantum/Foundation/PureStateTraceDistance.top_projection_minimizes_trace_distance`
- Dependency: [D5/S3/Quantum/Foundation/FiniteTraceDistance](FiniteTraceDistance.md)
