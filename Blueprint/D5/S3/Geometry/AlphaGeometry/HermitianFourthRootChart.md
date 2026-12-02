# Hermitian fourth-root chart

## Abstract

The smooth fourth-root immersion of positive trace-one Hermitian matrices.

Gibilisco and Isola's Definition 4.5 at p = 4 uses the Euclidean immersion A ↦ 4 A^(1/4). The chart uses complex Hermitian matrices over the reals and the existing affine trace-one coordinates.

The fourth power is the composition of the square map with itself. At a positive definite Y, both square derivatives are injective. In the real Hermitian readout at an eigenbasis of Y, each Jordan operator acts by the sum of two positive eigenvalues. The composite multiplier is (y_i² + y_j²)(y_i + y_j), including 4 y_i³ when y_i = y_j. The pointwise inverse function theorem and the functional-calculus inverse identities give the smooth fourth root and its injective differential.

**Definition 1.1 (Fourth-root embedding).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.alphaEmbed4`

*Formalization.* `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.alphaEmbed4` (`✓ std3`).

*Citation.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

Four times the continuous-functional-calculus power with exponent 1/4.

**Theorem 1.2 (Smooth Hermitian fourth root).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.root4_contDiffAt`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.root4_contDiffAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The functional-calculus fourth root is infinitely differentiable at every positive definite Hermitian matrix.

**Theorem 1.3 (Injective fourth-root differential).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.root4_derivative_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.root4_derivative_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every positive definite Hermitian matrix the real Fréchet differential of the fourth root is injective.

**Theorem 1.4 (Quartic trace level).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.chart_level_one`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.chart_level_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n > 0 at a positive definite chart point, the trace of the fourth power of the unscaled root equals one.

**Theorem 1.5 (Smooth density immersion).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.immersion4_contDiffAt`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.immersion4_contDiffAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scaled fourth root composed with the affine density coordinates is infinitely differentiable on their positive definite locus.

**Theorem 1.6 (Injective density-immersion differential).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.immersion4_derivative_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.immersion4_derivative_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n > 0 the scaled immersion has injective differential at every positive definite chart point.

## References

- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.alphaEmbed4`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.chart_level_one`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.immersion4_contDiffAt`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.immersion4_derivative_injective`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.root4_contDiffAt`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.root4_derivative_injective`
- Dependency: [D5/S3/Geometry/AlphaGeometry/HermitianCubeDerivative](HermitianCubeDerivative.md)
