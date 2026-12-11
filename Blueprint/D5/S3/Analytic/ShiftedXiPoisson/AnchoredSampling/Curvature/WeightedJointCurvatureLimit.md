# Joint cap and weak gap curvature limit

## Abstract

Compute the first correction to the optimal weighted curvature as the cap and gap weights shrink

**Theorem 1.1 (An additive correction from the shrinking cap).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedJointCurvatureLimit.joint_curvature_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedJointCurvatureLimit.joint_curvature_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix α > 0 and let ε approach zero through positive values. Choose a share t(ε) in [0,1] and a cap c(ε) > 0, both constraints holding eventually, with c(ε) tending to zero. Put β = αεt(ε), γ = αε(1 − t(ε)) and s = ε^(1/4). For the same weights let L(ε) be the infimum of the zero-cap Hessian over legal depths and unit directions. Let m(ε) be the optimal physical strong-convexity modulus at cap c(ε). Then (L/α − 4)/s tends to (40/3)(6/5)^(1/4), and (c(ε)^5 m − L)/(αc(ε)) tends to 1/2.

The rescaled modulus c(ε)^5 m equals the infimum of the normalized Hessian over 0 < u < v ≤ 1 and Euclidean unit directions. Compare a design within c(ε)² of the finite-cap infimum with a zero-cap minimizing design. The anchor floor keeps both families away from zero inner depth. The relative outer bound then makes their weighted outer Hessian tend to zero, while the anchor Hessian forces both depths to one and the sum of the direction coordinates to zero. The Hessian of 1/(2uv) tends to 1/2 in those directions. The comparison in both directions transfers that coefficient to the infima.

Positive α provides the nonzero anchor scale and the reference value 4α. The share interval gives nonnegative gap weights, including the pure inner and pure outer cases. A positive cap gives a nonempty physical depth triangle. With α = 1, t = 0 and c = 1, the physical modulus is at least 81/16 for every ε > 0, while L tends to 4. Thus a fixed cap can rule out a correction quotient of 1/2. If c(ε)/s tends to a finite λ, adding the two corrections gives the limit (40/3)(6/5)^(1/4) + λ/2 for (c(ε)^5 m/α − 4)/s.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedJointCurvatureLimit.joint_curvature_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit](PureAnchorCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakOuterCurvatureLimit](WeakOuterCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit](WeightedCappedLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedHessianCapExpansion](WeightedHessianCapExpansion.md)
