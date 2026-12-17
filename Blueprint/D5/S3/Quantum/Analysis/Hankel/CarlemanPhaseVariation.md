# Scalar variation over a phase period

## Abstract

Scalar variation over a phase period

**Theorem 1.1 (The scalar mode changes along a nondecreasing prefix of span at most one period sum to at most one half).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation.carlemanSpectrum_phasePartitionVariation_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation.carlemanSpectrum_phasePartitionVariation_le` (`✓ std3`). ∎

*Citation.* loning (2026). *Uniform finite-width comparison at order two*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9957#issuecomment-7627558536>.

*Commentary.*

Only the samples from index zero through the last index enter the bound. For each integer mode these samples advance through an interval whose endpoints are the first and last rescaled samples. The span condition keeps the intervals ordered across modes. Add the variation on finitely many of them in order, then take the supremum over the finite families. The full-line variation bounds the result by one half. Evenness gives the same estimate for negative scale. At zero scale all frequency arguments are zero under Lean's division convention, so the bound is strict. It is also strict for a span shorter than one period. Extend the prefix to complete the period. At nonzero scale an alias on one side of the spectral maximum contributes a positive additional change.

For a nonzero scale, a step from zero to one period reaches one half by telescoping the alias changes on the two half-lines. Returning from one period to zero doubles the sum while retaining the endpoint span. Advancing one more period also doubles the sum and retains monotonicity. These sharpness and necessity examples are analytic and have not been checked in Lean.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation.carlemanSpectrum_phasePartitionVariation_le`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation](CarlemanSpectrumVariation.md)
