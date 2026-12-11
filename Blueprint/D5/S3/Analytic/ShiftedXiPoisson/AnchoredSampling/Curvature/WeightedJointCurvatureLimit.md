# Joint cap and weak gap curvature limit

## Abstract

Compute the first correction to the optimal weighted curvature as the cap and gap weights shrink

**Theorem 1.1 (An additive correction from the shrinking cap).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedJointCurvatureLimit.joint_curvature_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedJointCurvatureLimit.joint_curvature_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix α > 0 and let ε approach zero through positive values. Choose a share t(ε) in [0,1] and a positive cap c(ε), both constraints holding eventually. Put β = αεt(ε), γ = αε(1 − t(ε)) and s = ε^(1/4). If c(ε)/s tends to λ, let m be the optimal physical strong-convexity modulus for these weights on the triangle capped at c(ε). Then (c(ε)^5 m/α − 4)/s tends to (40/3)(6/5)^(1/4) + λ/2. The share can vary with ε and can take either endpoint.

The physical modulus becomes the infimum of the normalized Hessian over legal depths and Euclidean unit directions. Compare a design within s² of the finite-cap infimum with a zero-cap minimizing design. The anchor floor keeps both families away from zero inner depth. The relative outer bound then makes their weighted outer Hessian tend to zero, while the anchor Hessian forces both depths to one and the sum of the direction coordinates to zero. The Hessian of 1/(2uv) tends to 1/2 in those directions. The comparison in both directions transfers that coefficient to the infima.

Positive α provides the nonzero anchor scale and the reference value 4α. The share interval gives nonnegative gap weights, including the pure inner and pure outer cases. A positive cap gives a nonempty physical depth triangle. A finite ratio limit supplies the scale of the cap correction.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedJointCurvatureLimit.joint_curvature_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit](PureAnchorCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakOuterCurvatureLimit](WeakOuterCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit](WeightedCappedLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedHessianCapExpansion](WeightedHessianCapExpansion.md)
