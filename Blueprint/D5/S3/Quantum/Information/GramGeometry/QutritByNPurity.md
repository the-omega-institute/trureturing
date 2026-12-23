# Real three-by-n purity

## Abstract

Sharp purity on two real Euclidean factors of dimensions 3 and n.

**Theorem 1.1 (The attained purity depends on n modulo four).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/QutritByNPurity.sharp_normalized_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/QutritByNPurity.sharp_normalized_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take n > 0 and express the two real Euclidean factors in orthonormal coordinates. Fix the expectation on every real product vector to that of the identity divided by 3n. Every positive semidefinite matrix with these expectations has trace one. The maximum purity is (9n − δ)/(3n)^2, with δ equal to 0, 6, 8 and 6 for residues 0, 1, 2 and 3 modulo four, respectively.

After rescaling by 3n, each oriented two-plane of the first factor selects a real skew contraction. The squared Frobenius deficits form a positive semidefinite quadratic form on real three-space. In odd order the defect is at least one on every unit direction. When n is two modulo four, the signed matching polynomial has at least one zero on the unit circle in every direction plane. Two orthogonal zero directions each lose at least two units.

Write n = 4q + r. Use q full quaternion multiplication blocks and one block with r right coordinates in the same coordinate convention. The raw traces of the squares of the residual blocks are 0, 3, 10 and 21. Their orthogonal sum with the full blocks gives one positive semidefinite state attaining the bound in each dimension.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/QutritByNPurity.sharp_normalized_purity`
- Dependency: [D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds](../../../LinearAlgebra/Matrix/RealSkewSpectralBounds.md)
- Dependency: [D5/S3/QuadraticForms/SignedSkewPolynomial](../../../QuadraticForms/SignedSkewPolynomial.md)
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
- Dependency: [D5/S3/Quantum/Foundation/RealProductBlockPurity](../../Foundation/RealProductBlockPurity.md)
- Dependency: [D5/S3/Quantum/Foundation/RectangularSkewPurity](../../Foundation/RectangularSkewPurity.md)
- Dependency: [D5/S3/Topology/LowDimensionalBorsukUlam](../../../Topology/LowDimensionalBorsukUlam.md)
