# Scalar variation over a phase period

## Abstract

Scalar variation over a phase period

**Theorem 1.1 (The sum of the scalar mode changes is at most one half).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation.carlemanSpectrum_phasePartitionVariation_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation.carlemanSpectrum_phasePartitionVariation_le` (`✓ std3`). ∎

*Citation.* loning (2026). *Uniform finite-width comparison at order two*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9957#issuecomment-7627558536>.

*Commentary.*

The adjacent samples for each integer mode lie in its own frequency interval. Adjacent intervals meet at their endpoints. Add the variation on finitely many of them in order, then take the supremum over the finite families. The full-line variation bounds the result by one half. Evenness gives the same estimate for negative scale. At zero scale all frequency arguments are zero under Lean's division convention.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation.carlemanSpectrum_phasePartitionVariation_le`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation](CarlemanSpectrumVariation.md)
