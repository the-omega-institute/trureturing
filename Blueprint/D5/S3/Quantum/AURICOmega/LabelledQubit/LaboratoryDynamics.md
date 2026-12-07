# Critical purity in the fixed laboratory basis

## Abstract

Each laboratory step conjugates by the native beat, dephases in the fixed axis frame, then squares and trace-normalizes. The accumulated beat carries the co-moving trajectory to this fixed basis.

**Theorem 1.1 (Exact conjugacy at each time).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics.fixedFrameOrbit_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics.fixedFrameOrbit_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every gate stream, every real initial matrix and each natural time, the laboratory iterate equals the chronological transport of the corresponding co-moving iterate. The co-moving row uses the inverse product through the gate just applied.

**Theorem 1.2 (Almost-sure purity of the fixed-basis density).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics.critical_fixedFrame_trace_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics.critical_fixedFrame_trace_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each fixed nonzero signed vector of squared radius at most one, almost every infinite uniform gate stream has the following property simultaneously for all six row and column preparations. The fixed-basis matrix has trace one at every time. Its trace purity has lower limit one quarter and upper limit one half, and the average purity over the first n times tends to one quarter.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics.critical_fixedFrame_trace_purity`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics.fixedFrameOrbit_eq`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame](LaboratoryFrame.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw](NativeMatrixLaw.md)
