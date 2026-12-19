# Recover genuine dual-number coordinates from a divided trace

## Abstract

Recover genuine dual-number coordinates from a divided trace.

**Theorem 1.1 (Two calibrated trace observations separate the quotient and its residue identifies units).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration.quotient_trace_observation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration.quotient_trace_observation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a commutative algebra over F equipped with an algebra equivalence to the Mathlib dual numbers. Assume 2≠0, decidable field equality and a trace τ transported to τ(r+dε)=r+d. Take one calibration B with τ(B)=0 and τ(B²)≠0. The pairing determinant on 1 and B is the negative square of the corresponding coordinate determinant. The centered ratio τ(B³)/(2τ(B²)) is the nonzero residue of B. For every A₀, the values τ(A₀) and τ(A₀B) recover both coordinates. Two quotient elements are equal exactly when these two trace observations agree.

For any quotient element A₀, center Q=A₀−τ(A₀). Its residue is τ(A₀) plus τ(Q³)/(2τ(Q²)) if τ(Q²)≠0 and plus zero otherwise. The element is a unit exactly when that recovered residue is nonzero. The field application requires identification of the quotient by the square of the maximal ideal, the radical of the divided-trace pairing and the functional transported by one normalized uniformizer.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration.quotient_trace_observation`
