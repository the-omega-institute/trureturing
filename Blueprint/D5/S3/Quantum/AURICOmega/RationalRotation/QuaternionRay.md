# Rational rotations and rational rays of integer quaternions

## Abstract

Every rational rotation of three-space is the rotation of integer quaternions on exactly one rational ray, is a Cayley matrix or a half-turn according to the scalar part, and has a rational unit quaternion on its ray exactly when the squared norm is a rational square.

For an integer quaternion p with squared norm |p|² different from zero, Ad(p) is the rational matrix of the map that sends v to p v conj(p)/|p|². Two nonzero integer quaternions a and b lie on one rational ray, written Ray(a, b), when k a = l b for some nonzero integers k and l.

The matrix Cay(s) is (I − X)⁻¹(I + X) with X v = s × v, and turn(n) is the half-turn 2 n nᵀ/(n·n) − I. A rational matrix R is special orthogonal, written SO(R), when its transpose is a left inverse and its determinant is one. A rational unit quaternion is written as an integer quaternion divided by a positive integer.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The matrix of a quaternion and of its conjugate).**

$$\forall p \in IntegerQuaternions,\; \left(\forall v \in RationalVectors,\; \operatorname{Ad}\left(p\right) \cdot v = \frac{p \cdot v \cdot {\overline{p}}}{\left|p\right|^{2}}\right) \land \operatorname{Ad}\left({\overline{p}}\right) = \operatorname{Ad}\left(p\right)^{T}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.adjoint_matrix_conj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exponent T stands for the transpose. The Lean statement contains the case p = 0 by the convention that the denominator 0 is replaced by 1. This case has no geometric meaning.

The clauses are Omega.Geometry.Cayley3D.adjointMatrix_apply and adjointMatrix_conj.

**Theorem 1.2 (Nonzero and zero scalar part).**

$$\forall v \in IntegerVectors,\; \left(\forall t \in \mathbb{Z},\; t \ne 0 \Rightarrow \operatorname{Cay}\left(\frac{v}{t}\right) = \operatorname{Ad}\left(t + v\right)\right) \land \operatorname{turn}\left(v\right) = \operatorname{Ad}\left(v\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.adjoint_matrix_scalar_cases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here t + v is the quaternion with scalar part t and vector part v, and v alone has scalar part zero. For v = 0 the second clause holds by the same convention about the denominator 0 on both sides.

The clauses are Omega.Geometry.Cayley3D.cayley_divide and halfTurn_eq_adjointMatrix.

**Theorem 1.3 (Every rational rotation comes from exactly one ray).**

$$\forall R \in RationalMatrices,\; \operatorname{SO}\left(R\right) \Leftrightarrow \left(\exists p \in IntegerQuaternions,\; \left(p \ne 0 \land \operatorname{Ad}\left(p\right) = R\right) \land \left(\forall q \in IntegerQuaternions,\; q \ne 0 \Rightarrow \left(\operatorname{Ad}\left(q\right) = R \Leftrightarrow \operatorname{Ray}\left(q, p\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.special_orthogonal_iff_unique_ray` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The theorem covers all rational rotations, those of trace minus one included.

The two directions are Omega.Geometry.Cayley3D.existsUnique_ray and specialOrthogonal_iff_exists_adjointMatrix.

**Theorem 1.4 (Trace minus one means half-turn).**

$$\forall R \in RationalMatrices,\; \operatorname{SO}\left(R\right) \Rightarrow \left(\left(\operatorname{tr}\left(R\right) = -1 \Leftrightarrow \left(\exists n \in IntegerVectors,\; n \ne 0 \land R = \operatorname{turn}\left(n\right)\right)\right) \land \left(\operatorname{tr}\left(R\right) = -1 \Rightarrow \left(\operatorname{axis}\left(R\right) \ne 0 \land R = \operatorname{turn}\left(\operatorname{axis}\left(R\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.trace_neg_one_iff_half_turn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer vector axis(R) is computed from R. It is the first row of R + I, multiplied by the denominator of R, that has a nonzero entry on the diagonal, and the third row if the first two have none.

The clauses are Omega.Geometry.Cayley3D.trace_neg_one_iff_halfTurn and halfTurnAxis_spec.

**Theorem 1.5 (Rational unit quaternions on a ray).**

$$\forall p \in IntegerQuaternions,\; p \ne 0 \Rightarrow \left(\left(\exists k \in \mathbb{N}, l \in \mathbb{N},\; l \ne 0 \land \left|p\right|^{2} \cdot l^{2} = k^{2}\right) \Leftrightarrow \left(\exists u \in RationalUnitQuaternions,\; \left(\operatorname{Ray}\left(u, p\right) \land u \ne -u\right) \land \left(\forall v \in RationalUnitQuaternions,\; \operatorname{Ray}\left(v, p\right) \Leftrightarrow \left(v = u \lor v = -u\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.unit_on_ray_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The left side says that |p|² is the square of the rational number k/l. For example 1 + i has squared norm 2, so its ray contains no rational unit quaternion.

This is Omega.PythSpinor.exists_unit_on_ray_iff.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.adjoint_matrix_conj`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.adjoint_matrix_scalar_cases`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.special_orthogonal_iff_unique_ray`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.trace_neg_one_iff_half_turn`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalRotation/QuaternionRay.unit_on_ray_iff`
