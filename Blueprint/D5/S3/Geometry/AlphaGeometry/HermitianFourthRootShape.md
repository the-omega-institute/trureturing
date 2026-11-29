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

**Theorem 1.4 (Outward normal differential).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.immersion4_shape_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.immersion4_shape_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When n > 0, the derivative of the outward normal at a positive definite chart point is the ambient shape operator applied to the differential of the scaled immersion.

**Theorem 1.5 (Second form from the ambient shape).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4_eq_shape`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4_eq_shape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When n > 0 at a positive definite chart point, each second form entry is minus the pairing of its first frame vector with the ambient shape applied to its second frame vector.

**Theorem 1.6 (Scalar curvature from the ambient shape).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.scalarCurvature_metric4_eq_shape`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.scalarCurvature_metric4_eq_shape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When n > 0 at a positive definite chart point, the scalar curvature of the actual pullback metric equals the squared real trace of the ambient shape minus the real trace of its square.

**Theorem 1.7 (Fourth-root scalar curvature in power sums).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.scalarCurvature_metric4_eq_quartic_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.scalarCurvature_metric4_eq_quartic_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a positive definite trace-one chart point in dimension n > 0, let pᵢ be the density eigenvalues and sⱼ = ∑ᵢ (pᵢ^(1/4))ʲ. For T = 2ns₂ + s₁² and U = 2ns₄ + 4s₁s₃ + 3s₂², the scalar curvature is ((T² − U)s₆ − 6Ts₈ + 18s₁₀)/(16s₆²). The real Hermitian readout in an eigenbasis has one coordinate for each diagonal entry and two for each unordered off-diagonal pair, with cubic derivative coefficient yᵢ² + yᵢyⱼ + yⱼ² on both off-diagonal coordinates. The eigenvalues yᵢ of the chart root have the same power sums as pᵢ^(1/4). The normal contractions are 3s₈/s₆ and 9s₁₀/s₆, and the rank-one trace contraction yields the ratio. The same argument covers repeated eigenvalues.

For Gibilisco and Isola’s p = 4 case, let A and B be positive definite complex density matrices of trace one in the same dimension n ≥ 2. Let a and b be their Hermitian eigenvalue vectors. The chart recovers each density matrix from its coordinates, so the chart metric at each state is the pullback of the real trace pairing under the embedding ρ ↦ 4ρ^(1/4). Positive definiteness makes the eigenvalues positive, and the trace condition makes their sum one. The curvature identity above therefore evaluates the two curvatures at the spectral ratios of a and b.

If a is more mixed than b, the decreasingly sorted prefix sums of a are bounded above by those of b and the totals agree. The positive transfer chain starts at b and ends at a. Each positive transfer is a T-transform, so the chain comparison gives scalar curvature at B less than or equal to scalar curvature at A. Equality holds exactly when a is a permutation of b, and the inequality is strict otherwise. Equal eigenvalue multisets also satisfy the prefix comparison, since their sorted vectors agree. This includes repeated eigenvalues. The chain and its comparison are given by `D5/S3/Geometry/AlphaGeometry/LogScalarCurvatureMonotone.moreMixed_positive_chain` and `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio_chain`.

## References

- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio_chain`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.immersion4_shape_derivative`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.metric4`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.scalarCurvature_metric4_eq_quartic_ratio`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.scalarCurvature_metric4_eq_shape`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.secondForm4_eq_shape`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape.shape4`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/LogScalarCurvatureMonotone.moreMixed_positive_chain`
- Dependency: [D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart](HermitianFourthRootChart.md)
- Dependency: [D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss](HermitianImmersionGauss.md)
