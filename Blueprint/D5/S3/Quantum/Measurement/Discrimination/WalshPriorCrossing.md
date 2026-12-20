# Exact finite prior areas and Walsh second moments

## Abstract

Exact finite prior areas and Walsh second moments

**Theorem 1.1 (The finite-knot prior areas are exact).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.average_finite_area`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.average_finite_area` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The partition runs from zero to one in nondecreasing order. Every reliability lies in that interval, and each partition segment stays on one side of each reliability breakpoint. The weighted area then equals the sum of the displayed quadratic terms for arbitrary real weights. A probability-weighted average uses nonnegative weights with total one.

**Theorem 1.2 (Parity balance equates the selected and independent second moments).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.no_second_gain_from_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.no_second_gain_from_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each parity sign has square one. If the total weight is one and the weighted signs sum to zero, the selected and independent second moments agree, and the independent moment minus the erased moment equals b².

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.average_finite_area`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.no_second_gain_from_parity`
