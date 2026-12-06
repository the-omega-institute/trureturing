# Phase-Bell record matrices and Fourier readout

## Abstract

Exact CFC trace norm of the physical flagged phase-Bell matrix and its two-record readout.

**Theorem 1.1 (Normalize the actual phase-Bell outer products).**

Lean statement: `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseBellDensity_outer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseBellDensity_outer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unnormalized phase vectors live on equal-coordinate basis states. Multiplicativity of real phase characters rewrites the resulting weighted outer products as an additive phase expectation.

**Theorem 1.2 (Read the trace norm of the full flagged partial transpose).**

Lean statement: `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseFlagBlockPT_traceNorm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseFlagBlockPT_traceNorm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The partial transpose is a weighted swap on each flag block, so its actual Gram is diagonal. The fibre count cancels the Bell normalization exactly. This calculation uses the existing CFC trace norm and permits any finite flag set, including zero-mass flags.

**Theorem 1.3 (Two records give a maximum of two Fourier amplitudes).**

Lean statement: `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseTwoRecord_traceNorm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseTwoRecord_traceNorm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two flag masses are the half-sum and half-difference of a prior and its signed version. Summing their absolute Fourier amplitudes gives the larger of the two magnitudes at every frequency.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseBellDensity_outer`
- Truth anchor: `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseFlagBlockPT_traceNorm`
- Truth anchor: `D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix.phaseTwoRecord_traceNorm`
- Dependency: [D5/S3/Quantum/Foundation/FiniteTraceDistance](../../../Foundation/FiniteTraceDistance.md)
