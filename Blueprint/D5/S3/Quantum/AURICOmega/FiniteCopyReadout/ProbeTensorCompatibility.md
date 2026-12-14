# The tensor probes and the physical purity

## Abstract

The tensor probes and the physical purity

**Theorem 1.1 (The normalized test input is a tensor product of one density).**

Lean statement: `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/ProbeTensorCompatibility.probe_eq_identical_copies`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/ProbeTensorCompatibility.probe_eq_identical_copies` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, finite-copy child dimension for cyclic shifts*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Taking a product of trace-one copies gives exactly the normalization of the tensor outer product.

**Theorem 1.2 (The total block weight is the trace of the output square).**

Lean statement: `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/ProbeTensorCompatibility.readout_total_eq_trace_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/ProbeTensorCompatibility.readout_total_eq_trace_square` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Quantum Geometry, finite-copy child dimension for cyclic shifts*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/4144fbd66b2faebbafcde0d7e98a1a5efef0a1f0/books/quantum-geometry/en/appendix-j-s02-klein64-path-sampling.md>.

*Commentary.*

Hermitian symmetry pairs reverse entries as complex conjugates, giving the squared-entry denominator.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/ProbeTensorCompatibility.probe_eq_identical_copies`
- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteCopyReadout/ProbeTensorCompatibility.readout_total_eq_trace_square`
- Dependency: [D5/S3/Quantum/AURICOmega/FiniteCopyReadout/CyclicProbeReadouts](CyclicProbeReadouts.md)
- Dependency: [D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper](FiniteUpper.md)
- Dependency: [D5/S3/Quantum/AURICOmega/FiniteCopyReadout/PhysicalLower](PhysicalLower.md)
- Dependency: [D5/S3/Quantum/AURICOmega/FiniteCopyReadout/TensorProbe](TensorProbe.md)
