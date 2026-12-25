# Rational Quaternion Plane Norm Ratios

## Abstract

An obstruction to realizing three norm-ratio square classes in a rational quaternion plane.

**Definition 1.1 (Norm-ratio square class).**

Lean statement: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/NormRatios.HasNormRatio`

*Formalization.* `D5/S3/Geometry/Orthogonality/QuaternionPlanes/NormRatios.HasNormRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A rational multiplier is realized modulo squares when the squared norms of two nonzero members of the subspace have that ratio up to a nonzero rational square.

**Theorem 1.2 (Dimension obstruction).**

Lean statement: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/NormRatios.finrank_ge_three_of_norm_ratios`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/QuaternionPlanes/NormRatios.finrank_ge_three_of_norm_ratios` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Juan Pablo Traverso Gianini (2026). *The Gauss–Legendre three-square theorem in Lean*. URL: <https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5>.

*Commentary.*

If a rational Hamilton quaternion subspace realizes the norm-ratio square classes of two, three and five, its dimension is at least three. The realizing pair can differ for each multiplier.

In dimension at most two, each realized multiplier scales the norm square of every member by the ternary closure operation and a rational rescaling. Pair those scaled members with a nonzero orthogonal quaternion to obtain three-square representations. Clear the starting rational denominator by a square. A power of two adjusts the parity of the two-adic valuation, and the products of three and five cover the odd residues modulo eight. The resulting member gives a three-square representation of an integer in the forbidden Legendre class.

## References

- Truth anchor: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/NormRatios.HasNormRatio`
- Truth anchor: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/NormRatios.finrank_ge_three_of_norm_ratios`
- Dependency: [D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure](Closure.md)
- Dependency: [D5/S3/QuadraticForms/LegendreThreeSquares](../../../QuadraticForms/LegendreThreeSquares.md)
