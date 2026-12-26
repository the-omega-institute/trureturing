# Uniform output entropy and rank drops

## Abstract

The uniform prior on the original cell gives two output Shannon bits per active affine axis.

**Theorem 1.1 (Uniform cell input gives exactly two bits per live axis).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/UniformAffineEntropy.uniform_affine_output_entropy_bits`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/UniformAffineEntropy.uniform_affine_output_entropy_bits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each realized output has the same number of preimages, so its mass is the reciprocal of the image cardinality. The image has four possibilities for each live axis. Summing the Shannon entropy atoms over that image and converting to bits gives twice the number of live axes.

For a map and its post-composition, apply the theorem twice with the same original uniform input. Subtracting shows that each lost axis reduces this output entropy by two bits.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/UniformAffineEntropy.uniform_affine_output_entropy_bits`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine](FiniteAffine.md)
