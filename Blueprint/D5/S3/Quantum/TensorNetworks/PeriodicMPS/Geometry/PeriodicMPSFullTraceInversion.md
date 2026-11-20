# Full tensor inversion for length-two spanning binary periodic cores

## Abstract

Full tensor inversion for length-two spanning binary periodic cores

**Theorem 1.1 (Pointwise core inversion from the full amplitude).**

Lean statement: `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceInversion.core_eq_smul_algEquiv_of_traceWord_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceInversion.core_eq_smul_algEquiv_of_traceWord_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Adam Czapliński; Mateusz Michałek; Tim Seynnaeve (2023). *Uniform matrix product states from an algebraic geometer's point of view*. DOI: [10.1016/j.aam.2022.102417](https://doi.org/10.1016/j.aam.2022.102417). URL: <https://arxiv.org/abs/1904.07563v1>.

*Commentary.*

At any length n ≥ 6, if the length-two words of both cores span the two-by-two bond matrices, equality of the full trace tensors determines their cores up to a common algebra automorphism and a scalar whose nth power is one. The proof blocks the ring into lengths two, two and n − 4 and recovers the letters from the ordered two-letter products. Czapliński, Michałek and Seynnaeve proved generic full-tensor inversion at n ≥ 5.

**Theorem 1.2 (Projective recovery of weighted traces and determinants).**

Lean statement: `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceInversion.weighted_invariants_of_projector_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceInversion.weighted_invariants_of_projector_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Adam Czapliński; Mateusz Michałek; Tim Seynnaeve (2023). *Uniform matrix product states from an algebraic geometer's point of view*. DOI: [10.1016/j.aam.2022.102417](https://doi.org/10.1016/j.aam.2022.102417). URL: <https://arxiv.org/abs/1904.07563v1>.

*Commentary.*

For length-two spanning cores, equality of the full projectors gives a common nonzero scalar z for the two traces and z² for the determinants and mixed trace. These are intrinsic projective invariants on the specified locus.

## References

- Truth anchor: `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceInversion.core_eq_smul_algEquiv_of_traceWord_eq`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceInversion.weighted_invariants_of_projector_eq`
- Dependency: [D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity](PeriodicMPSBlockRigidity.md)
- Dependency: [D5/S3/Quantum/TensorNetworks/PeriodicMPSProjectiveCoordinates](../../PeriodicMPSProjectiveCoordinates.md)
