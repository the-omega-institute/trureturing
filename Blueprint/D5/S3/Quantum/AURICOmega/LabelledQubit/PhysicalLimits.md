# Almost-sure trace purity of the real matrix orbit

## Abstract

Under the critical conditional row law, the real matrix orbit has unit trace and the three single-sheet purity limits on one event for all six families.

The matrix orbit starts at the prepared density. At each step it dephases in the selected vertex frame at critical retention, squares the resulting four-by-four matrix, and divides by the trace of that square. Induction with the matrix beat identifies each iterate with the density of the signed Bloch orbit.

**Theorem 1.1 (Joint almost-sure limits for all six families).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits.critical_trace_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits.critical_trace_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any previous row and any nonzero real signed amplitude vector whose squared radius is at most one. Almost every row stream under the conditional law of that previous row satisfies the following jointly for every row and column family. The matrix has trace one at every natural time. With purity defined as the trace of the square, its lower limit is one quarter, its upper limit is one half, and the average of the first n purities tends to one quarter as n tends to infinity.

The probability-one event comes from the scalar critical radius and purity theorem. At each iterate the matrix trace of the square equals the scalar population purity, so the same event serves each matrix family.

**Theorem 1.2 (The matrix center is fixed at every time).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits.center_matrix_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits.center_matrix_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every row stream, family and natural time, the matrix trajectory from zero signed amplitude stays at the initial density, one quarter of the identity. The trace of its square is always one quarter.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits.center_matrix_orbit`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits.critical_trace_purity`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius](CriticalRadius.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix](PhysicalMatrix.md)
