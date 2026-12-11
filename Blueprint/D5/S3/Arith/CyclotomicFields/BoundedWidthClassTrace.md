# Bounded ordinary class width gives sharp p-power norm stabilization

## Abstract

Bounded ordinary class width gives sharp p-power norm stabilization

**Theorem 1.1 (Every extra coefficient valuation digit costs a full nilpotent block).**

Lean statement: `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.width_compensates`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.width_compensates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the width r lies below p to the s plus one and the kth term index is divisible by p to the a, then the power k minus one covers r times the positive part of a minus s. No subcritical-width assumption is used.

**Theorem 1.2 (The full ordinary trace lands at the precision predicted by the width).**

Lean statement: `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.whole_trace_precision`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.whole_trace_precision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A block of r powers of the rotation minus identity gains one p-digit. The exact binomial identity supplies the coefficient valuation bound. Combining them term by term makes the trace a p to the j minus s multiple, with no assumption about cancellation between coefficients.

**Theorem 1.3 (The ordinary norm preserves the full p-power truncation after the sharp delay).**

Lean statement: `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.norm_precision_core`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.norm_precision_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the arithmetic norm quotient by the indicated trace, surjectivity and the trace precision give the exact pullback criterion for divisibility by any p-power of height h at j at least h plus s. In the actual tower norm commutes with reflection. An abstract cyclic signed monomial model meets the ordinary genus requirement and fails one level earlier; it is not a realized number field.

**Theorem 1.4 (A finite p-primary group cannot hide a new digit beyond a vanished one).**

Lean statement: `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.norm_stops_if_lower_exponent`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.norm_stops_if_lower_exponent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the exact truncation already sees that the lower exponent divides the preceding p-power, finite p-primary nilpotence forces the entire upper exponent to divide it as well. Applied separately to the actual reflection-minus ordinary groups, this gives a stopping test at one unsaturated rank layer. The ordinary even genus still grows, and no WSS prime or candidate is asserted.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.norm_precision_core`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.norm_stops_if_lower_exponent`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.whole_trace_precision`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/BoundedWidthClassTrace.width_compensates`
