# Physical returns of the reflection-paired prime clocks

## Abstract

Physical returns of the reflection-paired prime clocks

**Theorem 1.1 (Common reflection takes the self-adjoint part).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.paired_channel_eq_self_adjoint_part`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.paired_channel_eq_self_adjoint_part` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

In the orthonormal real operator basis, averaging over common reflection averages the forward channel and its transpose. The transpose is the Hilbert–Schmidt adjoint in these coordinates.

**Theorem 1.2 (The three non-scalar blocks).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.blocks_symmetric_traceless`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.blocks_symmetric_traceless` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

The left, right, and joint rotation blocks are symmetric and each has trace zero.

**Theorem 1.3 (Baselines and independent-step return differences).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.physical_paired_return_formulas`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.physical_paired_return_formulas` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

The Bell and uniform twelve-ray one-step returns are one sixteenth and one quarter. Their increments after a second independent draw are the sum of the three squared Frobenius norms divided by sixteen and the squared joint-block norm divided by twelve, respectively.

**Theorem 1.4 (Detection by the uniform twelve-ray test).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.physical_real_detects_joint`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.physical_real_detects_joint` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

The real-ray return increases strictly after an independent second draw exactly when the joint rotation block is nonzero.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.blocks_symmetric_traceless`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.paired_channel_eq_self_adjoint_part`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.physical_paired_return_formulas`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks.physical_real_detects_joint`
- Dependency: [D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns](../ReflectionMemoryReturns.md)
