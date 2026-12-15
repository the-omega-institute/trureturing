# Output densities under reuse of one sampled word

## Abstract

Output densities under reuse of one sampled word.

**Theorem 1.1 (Diagonal output law for a pure input).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallDensities.sharedWordOutput_pure_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallDensities.sharedWordOutput_pure_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Parallel quantum queries for a hidden route*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md>.

*Commentary.*

The diagonal is the pushforward of the independent residue pair and the squared input amplitudes.

**Theorem 1.2 (Trace rule for the physical output).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallDensities.physicalLongDecision_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallDensities.physicalLongDecision_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Parallel quantum queries for a hidden route*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md>.

*Commentary.*

The realized bilateral matrix acts on both registers by its tensor square. After dephasing, the diagonal of the effect gives the conditional measurement probabilities.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallDensities.physicalLongDecision_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallDensities.sharedWordOutput_pure_density`
- Dependency: [D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw](../ProjectiveDepth/UniformSideLaw.md)
- Dependency: [D5/S3/Quantum/AURICOmega/QuantumDepth/AxisDephasing](AxisDephasing.md)
- Dependency: [D5/S3/Quantum/AURICOmega/QuantumDepth/ResidueLaw](ResidueLaw.md)
