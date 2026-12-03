# Integrated Möbius Odd Floor

## Abstract

Integrated Möbius odd-floor kernel

**Theorem 1.1 (Exact two-ramp convolution identity).**

Lean statement: `D5/S3/Weil/Analytic/Parity/MoebiusOddFloor.sum_moebius_integrated_odd_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/Parity/MoebiusOddFloor.sum_moebius_integrated_odd_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real height T and nonnegative width w, integrate the parity of floor(exp(T−u)/n) over 0 < u ≤ w and sum these integrals against the Möbius values for 1 ≤ n ≤ floor(exp T). The sum equals min(w,max(0,T)) − 2 min(w,max(0,T−log 2)).

The parity is the difference of two floor terms. After interchanging the finite sum and integral, all terms above floor(exp(T−u)) vanish. The earlier Möbius floor cancellation leaves the two activation indicators. Integrating their exact support lengths gives the formula.

## References

- Truth anchor: `D5/S3/Weil/Analytic/Parity/MoebiusOddFloor.sum_moebius_integrated_odd_floor`
- Dependency: [D5/S3/Arith/MoebiusLogarithmic/ReciprocalBound](../../../Arith/MoebiusLogarithmic/ReciprocalBound.md)
