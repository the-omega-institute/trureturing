# Three probes determine the delayed return law

## Abstract

Three early probabilities determine the monitored return law when two cyclic directions remain.

**Theorem 1.1 (The entire first-return law from three probes).**

Lean statement: `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail.three_probes_determine`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail.three_probes_determine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* F. Alberto Grunbaum, Luis Velazquez, Albert H. Werner, Reinhard F. Werner (2013). *Recurrence for discrete time unitary evolutions*. URL: <https://arxiv.org/abs/1202.3903v3>.

*Commentary.*

In a cyclic space of dimension m+2, suppose the first m-1 positive ordinary overlaps vanish. The first m orbit vectors are orthonormal. The unitary maps the last of these vectors and the two remaining directions onto the detected line and the same two-dimensional complement.

Two such preparations with matching return probabilities at probes m and m+1 have the same full law if they also match at probe m+2 whenever both earlier probabilities are positive.

The first two potentially nonzero probabilities fix the moduli of the first two column parameters. After rephasing, the third fixes the real part of the remaining unit phase. Conjugation preserves the squared moduli at every probe. If either of the first two parameters vanishes, rephasing removes the final phase as well.

**Theorem 1.2 (A three-dimensional example with two matching probes).**

Lean statement: `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail.two_probes_insufficient`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail.two_probes_insufficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* F. Alberto Grunbaum, Luis Velazquez, Albert H. Werner, Reinhard F. Werner (2013). *Recurrence for discrete time unitary evolutions*. URL: <https://arxiv.org/abs/1202.3903v3>.

*Commentary.*

Two cyclic preparations in dimension three have first-return probabilities 1/4 and 9/64 at the first two probes. Their third probabilities are 225/1024 and 441/1024.

Both unitaries use the same first two columns in the terminal orthonormal basis. The third column differs by a sign. The surviving state reaches the third basis direction after two steps, so this sign changes the third probability.

## References

- Truth anchor: `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail.three_probes_determine`
- Truth anchor: `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail.two_probes_insufficient`
- Dependency: [D5/S3/QuantumChannels/ProjectionDiagnostics/CyclicMonitoredContraction](CyclicMonitoredContraction.md)
- Narrative reference: [D5/S3/QuantumChannels/ProjectionDiagnostics/CyclicMonitoredContraction](CyclicMonitoredContraction.md)
- Narrative reference: [D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredReturnConservation](MonitoredReturnConservation.md)
