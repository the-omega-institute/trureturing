# Defect of a real skew contraction

## Abstract

Kernel dimensions give lower bounds on the squared Frobenius loss of real skew contractions.

**Theorem 1.1 (Odd order and singular even order impose different minimum losses).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealSkewContractionDefect.skew_trace_defect_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealSkewContractionDefect.skew_trace_defect_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a real skew matrix of order n and assume I minus K transpose times K is positive semidefinite. The squared Frobenius loss n minus trace(K transpose times K) is at least one in odd order. In even order it is at least two when K is singular.

Every nonzero eigenvalue of K transpose times K lies in (0,1], so its trace is at most the rank. In odd order the determinant changes sign at minus K. For a singular matrix of even order, remove a coordinate where a first kernel vector is nonzero. A null vector of the resulting odd principal minor extends to a second independent kernel vector with a zero at that coordinate.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealSkewContractionDefect.skew_trace_defect_lower`
