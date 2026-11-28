# Gauss formula for Hermitian immersions

## Abstract

Scalar curvature of a regular immersion into the real Hermitian subspace.

The domain has n² − 1 real coordinates and the ambient real Hermitian space has dimension n². The immersion has injective differential on an open region with a differentiable orthogonal unit normal. The tangent frame and the normal give a basis there. In this basis an ambient linear map extending the normal derivative and killing the normal has tangential block −g⁻¹b and zero normal block.

**Definition 1.1 (Oriented Hermitian immersion).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.OrientedImmersion`

*Formalization.* `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.OrientedImmersion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A smooth immersion on an open coordinate region with a differentiable orthogonal unit normal.

**Definition 1.2 (Induced metric).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.rootMetric`

*Formalization.* `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.rootMetric` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Gram matrix of the immersion's derivatives along the coordinate basis.

**Theorem 1.3 (Gauss identity).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.coordinate_shape_gauss`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.coordinate_shape_gauss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a point of the region in positive dimension, the scalar curvature equals the square of the ambient shape trace minus the trace of its square.

**Theorem 1.4 (Local dependence of scalar curvature).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.scalarCurvature_congr_nhds`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.scalarCurvature_congr_nhds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two coordinate metrics agreeing on a neighborhood of a point have equal scalar curvature there.

## References

- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.OrientedImmersion`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.coordinate_shape_gauss`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.rootMetric`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss.scalarCurvature_congr_nhds`
- Dependency: [D5/S3/Geometry/AlphaGeometry/HermitianCubeDerivative](HermitianCubeDerivative.md)
