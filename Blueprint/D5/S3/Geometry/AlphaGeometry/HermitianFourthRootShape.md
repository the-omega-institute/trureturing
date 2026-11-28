# Hermitian fourth-root shape

## Abstract

The pullback metric and outward shape of the fourth-root density immersion.

The pullback metric is the Gram matrix for the real Hilbert–Schmidt pairing of the derivatives of the scaled immersion. At a chart point put Y = ρ^(1/4), d = √Tr(Y⁶), and u = Y³/d. Let P be the orthogonal projection away from u and let K be the differential of cubing at Y. The outward normal derivative along the scaled immersion is induced by PKP/(4d). The entry of the second fundamental form defined by pairing the normal with the derivative of a frame vector has the opposite sign.

**Definition 1.1 (Fourth-root pullback metric).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.metric4`

*Formalization.* `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.metric4` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The metric uses the derivatives of the actual matrix-valued CFC immersion.

**Definition 1.2 (Ambient shape operator).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.shape4`

*Formalization.* `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.shape4` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The compressed cube derivative PKP scaled by 1/(4d).

**Definition 1.3 (Second fundamental form).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4`

*Formalization.* `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pairing of the normal with the derivative of a tangent frame vector.

**Theorem 1.4 (Pullback metric in the Hermitian frame).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.metric4_eq_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.metric4_eq_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each positive definite chart point the ambient pullback equals the Gram matrix of the Hermitian frame.

**Theorem 1.5 (Outward normal differential).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.immersion4_shape_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.immersion4_shape_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When n > 0, the derivative of the outward normal at a positive definite chart point is the ambient shape operator applied to the differential of the scaled immersion.

**Theorem 1.6 (Second form from the ambient shape).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4_eq_shape`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4_eq_shape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When n > 0 at a positive definite chart point, each second form entry is minus the pairing of its first frame vector with the ambient shape applied to its second frame vector.

**Theorem 1.7 (Scalar curvature from the ambient shape).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.scalarCurvature_metric4_eq_shape`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.scalarCurvature_metric4_eq_shape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When n > 0 at a positive definite chart point, the scalar curvature of the actual pullback metric equals the squared real trace of the ambient shape minus the real trace of its square.

## References

- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.immersion4_shape_derivative`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.metric4`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.metric4_eq_gram`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.scalarCurvature_metric4_eq_shape`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4_eq_shape`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.shape4`
- Dependency: [D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart](HermitianFourthRootChart.md)
- Dependency: [D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss](HermitianImmersionGauss.md)
