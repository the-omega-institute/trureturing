# Exact dependent quartet planar Gram reconstruction

## Abstract

KramersDependentQuartetGram

**Theorem 1.1 (The published three-parameter family has the forced plus Gram).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.example56_plus_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.example56_plus_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With explicit real normalization constants and the planar cubic-root direction, the literal complex and transverse plus-component rows of Chterental–Đoković Example 5.6 have the stated six Gram edges. The proof uses the actual protected firstRelative and secondRelative definitions for quaternion component multiplication, with zero padding only outside the two-dimensional plus space.

**Theorem 1.2 (Two Gram-square identities determine all remaining planar entries).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.forced_planar_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.forced_planar_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the three indicated unit planar axes and the literal real and transverse offdiagonal Gram-square identities, the remaining entries are forced by a unit planar parameter. The parameter is constructed explicitly, with all sign and collinear cases included.

**Theorem 1.3 (Every supplied planar reflected Gram agrees with the published family).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.reconstruct_planar_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.reconstruct_planar_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The terminal theorem composes the actual six-edge Gram computation and forced planar parameter reconstruction. The geometric proof that a dependent quartet admits a common row-swap, its four imaginary Gram vectors lie in one plane, and equality of their Gram gives a common quaternionic unitary equivalence are written mathematics, not further native claims. The original family is credited to Chterental and Đoković; the full all-dependent classification is a scoped contribution to their Problem 6.3, not an unrestricted quaternionic or complex MUB exclusion.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.example56_plus_gram`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.forced_planar_gram`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.reconstruct_planar_gram`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation](../KramersCommonPhaseAutocorrelation.md)
