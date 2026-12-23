# Fixed-basis pinching under a normalized spin boost

## Abstract

A normalized spin boost gives a state-independent lower bound on the trace-norm defect under fixed pinching.

Yadin, Ma, Girolami, Gu and Vedral, Phys. Rev. X 6, 041028 (2016), equations (1) to (3), use commutation with dephasing to characterize strictly incoherent Kraus operators. Here a particular invertible normalized filtering action gives a quantitative failure of commutation.

**Theorem 1.1 (A spin flip witnesses a trace-norm defect on every input state).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect.boost_pinching_trace_norm_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect.boost_pinching_trace_norm_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be a self-adjoint involution with zero diagonal and let the input matrix be positive semidefinite with real trace one. Take real a and b with 0 ≤ b < a and a pinching strength eta in the closed unit interval. Use the normalized filter defined by a I+b X. The trace norm of filtering the pinched state minus pinching the filtered state is at least eta times 2ab/(a²+b²). The X expectation is a fractional linear function of the input expectation. Comparing the two orderings gives the stated lower bound using the trace-norm variational characterization.

**Theorem 1.2 (A coordinate state attains the boost defect bound).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect.boost_pinching_trace_norm_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect.boost_pinching_trace_norm_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the eight-dimensional spin flip with a four-dimensional spectator and the pure coordinate input at index zero. For 0 ≤ b < a and every nonnegative eta, the trace-norm defect equals eta times 2ab/(a²+b²). In the physical interval this realizes the all-state minimum from the lower bound. In particular a=5/3, b=4/3 and eta=1/2 give trace norm 20/41.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect.boost_pinching_trace_norm_attained`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect.boost_pinching_trace_norm_lower`
- Dependency: [D5/S3/Quantum/Foundation/FiniteTraceDistance](../../Foundation/FiniteTraceDistance.md)
- Dependency: [D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination](FlatBasisDephasingDiscrimination.md)
