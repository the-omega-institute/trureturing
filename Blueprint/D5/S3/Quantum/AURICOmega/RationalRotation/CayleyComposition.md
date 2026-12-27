# Inverse and composition of rational Cayley matrices

## Abstract

The rational Cayley transform is a bijection onto the rational rotations of trace different from minus one, two Cayley matrices compose by the rule of Rodrigues exactly when their parameters do not have dot product one, and every rational half-turn is a product of two Cayley matrices.

For a rational vector s with three coordinates let X be the matrix with X v = s × v, and let Cay(s) be the matrix (I − X)⁻¹(I + X). A rational matrix R is special orthogonal, written SO(R), when its transpose is a left inverse and its determinant is one. The trace is written tr(R).

The vector inv(R) is (R₃₂ − R₂₃, R₁₃ − R₃₁, R₂₁ − R₁₂) divided by 1 + tr(R). For a rational vector n different from zero, turn(n) is the half-turn 2 n nᵀ/(n·n) − I about the axis n. Equalities of rational matrices and vectors are equalities of values, whatever denominators are used.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The inverse of the Cayley transform).**

$$\left(\left(\forall s \in RationalVectors,\; \operatorname{inv}\left(\operatorname{Cay}\left(s\right)\right) = s\right) \land \left(\forall R \in RationalMatrices,\; \left(\operatorname{SO}\left(R\right) \land \operatorname{tr}\left(R\right) \ne -1\right) \Rightarrow \operatorname{Cay}\left(\operatorname{inv}\left(R\right)\right) = R\right)\right) \land \left(\forall R \in RationalMatrices,\; \left(\exists s \in RationalVectors,\; \operatorname{Cay}\left(s\right) = R\right) \Leftrightarrow \left(\operatorname{SO}\left(R\right) \land \operatorname{tr}\left(R\right) \ne -1\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalRotation/CayleyComposition.cayley_transform_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Cayley transform is therefore a bijection from the rational vectors onto the rational special orthogonal matrices with trace different from minus one.

The clauses are Omega.Geometry.Cayley3D.cayleyInverse_cayley, cayley_cayleyInverse and exists_cayley_iff.

**Theorem 1.2 (The composition law of Rodrigues).**

$$\forall a \in RationalVectors, b \in RationalVectors,\; \left(\operatorname{dot}\left(a, b\right) \ne 1 \Rightarrow \operatorname{Cay}\left(a\right) \cdot \operatorname{Cay}\left(b\right) = \operatorname{Cay}\left(\frac{a + b + \operatorname{cross}\left(a, b\right)}{1 - \operatorname{dot}\left(a, b\right)}\right)\right) \land \left(\left(\exists c \in RationalVectors,\; \operatorname{Cay}\left(c\right) = \operatorname{Cay}\left(a\right) \cdot \operatorname{Cay}\left(b\right)\right) \Leftrightarrow \operatorname{dot}\left(a, b\right) \ne 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalRotation/CayleyComposition.rodrigues_composition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here dot(a, b) and cross(a, b) are the dot product and the cross product. When the dot product is one, the product of the two matrices is a rotation of trace minus one and has no Cayley parameter.

The clauses are Omega.Geometry.Cayley3D.cayley_mul and exists_cayley_mul_iff.

**Theorem 1.3 (A half-turn is a product of two Cayley matrices).**

$$\forall n \in RationalVectors,\; n \ne 0 \Rightarrow \operatorname{Cay}\left(n\right) \cdot \operatorname{Cay}\left(\frac{n}{\operatorname{dot}\left(n, n\right)}\right) = \operatorname{turn}\left(n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalRotation/CayleyComposition.half_turn_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two parameters have dot product one, so this product is a case that the composition law excludes.

This is Omega.Geometry.Cayley3D.cayley_mul_sphereInverse.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalRotation/CayleyComposition.cayley_transform_inverse`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalRotation/CayleyComposition.half_turn_factorization`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalRotation/CayleyComposition.rodrigues_composition`
