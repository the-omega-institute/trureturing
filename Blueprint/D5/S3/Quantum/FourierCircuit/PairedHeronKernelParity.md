# Paired Heron constraints force raw site symmetry from stable kernel lines

## Abstract

Paired Heron constraints force raw site symmetry from stable kernel lines

**Theorem 1.1 (Paired Heron tests force simultaneous site symmetry when each sector has a fixed-parity kernel vector).**

Lean statement: `D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.actual_triple_forces_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.actual_triple_forces_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each sector is a symmetric unit-diagonal matrix with a nonzero kernel vector of one of the two fixed parities. The shared tests on the two matched site pairs prevent that vector from being supported on only one pair. The kernel equations on both pairs then force the off-parity entries to vanish, yielding symmetry of all three raw matrices.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.actual_triple_forces_swap`
