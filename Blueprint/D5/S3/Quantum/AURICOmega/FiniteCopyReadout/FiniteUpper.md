# One flag per shift achieves the bound for any positive copy count

## Abstract

One flag per shift achieves the bound for any positive copy count

**Theorem 1.1 (Discarding the remaining copies returns the first copy).**

Lean statement: `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper.discard_tail_of_copies`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper.discard_tail_of_copies` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, finite-copy child dimension for cyclic shifts*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

The canonical discard channel takes the partial trace over the tail. The tail tensor of unit-trace factors has trace one.

**Theorem 1.2 (Any positive number of copies admits the labelled realization).**

Lean statement: `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper.exact_flagged_mixture_on_copies`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper.exact_flagged_mixture_on_copies` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, finite-copy child dimension for cyclic shifts*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Compose the canonical discard channel with the one-copy channel for the flagged mixture.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper.discard_tail_of_copies`
- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper.exact_flagged_mixture_on_copies`
- Dependency: [D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FlaggedMixture](FlaggedMixture.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/ReconstructionChannels](../../ProcessReconstruction/ReconstructionChannels.md)
