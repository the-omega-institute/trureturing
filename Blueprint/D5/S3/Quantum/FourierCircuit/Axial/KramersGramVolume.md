# Strict Gram-volume non-affinity for a mixed-spectrum pencil

## Abstract

KramersGramVolume

**Theorem 1.1 (Strict weighted endpoint determinant-volume inequality).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume.spectral_volume_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume.spectral_volume_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a three-dimensional pencil whitened at its interior row, with real spectral endpoint factors all nonnegative and the average of two eigenvalue slopes strictly opposite in sign to the third, the weighted sum of the endpoint square-root determinant products is strictly less than the unit middle volume. The exact proof combines pairwise arithmetic-geometric mean with weighted square-root Cauchy and the negative mixed slope product, including zero endpoint factors.

**Theorem 1.2 (Signed determinant volumes do not lie on the pencil line).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume.signed_volume_not_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume.signed_volume_not_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The strict endpoint volume inequality excludes every assignment of signs to the determinant square roots, using the actual affine interpolation parameter and the unit squared middle volume.

**Theorem 1.3 (Any indefinite three-dimensional whitened spectrum excludes signed-volume affinity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume.mixed_spectrum_signed_volume_not_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume.mixed_spectrum_signed_volume_not_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The final theorem handles every possible ordering, zero eigenvalue and mixed-sign three-slope pattern, under the actual nonnegative endpoint spectral factors. It composes the preceding quantitative determinant-volume bound and signed interpolation exclusion. The attachment from the literal quaternionic Hopf Gram pencil to its interior-whitened spectrum, and the resulting nonzero phase derivative in the physical MUB extension system, remain written mathematics; this is not an unrestricted quartet exclusion.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume.mixed_spectrum_signed_volume_not_affine`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume.signed_volume_not_affine`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersGramVolume.spectral_volume_strict`
