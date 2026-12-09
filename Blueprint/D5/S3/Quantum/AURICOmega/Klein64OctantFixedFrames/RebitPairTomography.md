# Two rebits already show the change in product statistics

## Abstract

Real product statistics and a normalized-square update on two rebits.

**Theorem 1.1 (Equal input product statistics can give distinct Z⊗Z expectations).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitPairTomography.two_rebit_exact_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitPairTomography.two_rebit_exact_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two inputs are the identity plus half the sum or difference of the XX and YY Pauli words, divided by four. Both are real rational positive semidefinite matrices of trace one. Their expectations agree for every product of two real symmetric observables.

Retain the diagonal, multiply the other entries by c, and divide the square by its trace. Subtract the Z⊗Z expectation of the plus input from that of the minus input to get 2c²/(2+c²). The gap is positive when c is nonzero.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitPairTomography.two_rebit_exact_separation`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant](Invariant.md)
- Dependency: [D5/S3/Quantum/Foundation/ComplexLocalTomography](../../Foundation/ComplexLocalTomography.md)
