# Orientation of actual common-frame Bargmann transport

## Abstract

Orientation of actual common-frame Bargmann transport

**Theorem 1.1 (A literal raw transport loop is real exactly when its Bargmann signs agree).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.actual_trace_orientation_controls_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.actual_trace_orientation_controls_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For actual spinors with common positive trace real part and a common strictly smaller nonzero imaginary magnitude, the aligned sign patterns, and only those patterns, make the cyclic loop real. A common frame has not yet been proved to supply these hypotheses or the stripe rank matching.

**Theorem 1.2 (A strict flat Born product bounds the imaginary magnitude).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.flat_product_magnitude`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.flat_product_magnitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Real part one quarter and squared modulus strictly below one eighth imply imaginary magnitude below one quarter.

**Theorem 1.3 (Two real cyclic readouts force the three traces to agree).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.two_real_line_loops_force_trace_equality`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.two_real_line_loops_force_trace_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The imaginary parts may have unequal magnitudes. A common positive real part and the strict sector suffice. Independent derivation of the real readouts from the full physical stripe is not claimed.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.actual_trace_orientation_controls_transport`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.flat_product_magnitude`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction.two_real_line_loops_force_trace_equality`
- Dependency: [D5/S3/Quantum/FourierCircuit/BipartiteResidualElimination](BipartiteResidualElimination.md)
