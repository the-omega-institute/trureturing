# Affine coefficient collision and axis non-factorization

## Abstract

A coefficient collision and a two-axis nonfactorization in the affine image.

**Theorem 1.1 (The sums of all constants and all translations give the same matrix).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineCoefficientWitnesses.constants_translations_coefficient_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineCoefficientWitnesses.constants_translations_coefficient_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the constant sum, exactly one shift sends the input to the requested output. For translations, shifting a fixed input permutes the possible outputs. Each matrix entry in both sums is therefore one.

**Theorem 1.2 (A two-output superposition has a non-product two-axis slice).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineCoefficientWitnesses.affine_superposition_slice_nonfactorization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineCoefficientWitnesses.affine_superposition_slice_nonfactorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the input to two affine maps and use two nonzero complex coefficients. Suppose their outputs agree on the third axis and differ on each of the first two. At the common third coordinate, the two occupied positions give a nonzero diagonal product while the two crossed positions have zero amplitude. A product of one-axis amplitudes would make those products equal.

For the book example, the maps with codes 1344 and 1349 send the zero input to (0,0,0) and (1,1,0), respectively. The coefficients one over the square root of two and the imaginary unit over the square root of two are both nonzero. The general theorem applies at third coordinate zero.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineCoefficientWitnesses.affine_superposition_slice_nonfactorization`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineCoefficientWitnesses.constants_translations_coefficient_collision`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/ImageDimension](ImageDimension.md)
