# Near-minimizing weighted curvature

## Abstract

Locate near-minimizing normalized Hessian samples as the cap and total gap weight shrink

**Theorem 1.1 (The fourth-root depth gap and direction).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedNearMinimizerLocalization.weighted_near_minimizer_localization`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedNearMinimizerLocalization.weighted_near_minimizer_localization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix α > 0 and let ε approach zero through positive values. Put s = ε^(1/4). Choose a share t eventually in [0,1] and use weights (α, αεt, αε(1−t)). Write H for the directional Hessian of the cap-normalized cost and m for the optimal physical modulus. For any cap eventually in (0,1], there are normalized samples (u,v,d) with 0 < u < v ≤ 1 and Euclidean unit direction d such that 0 ≤ H−c^5 m < s² eventually and (H−c^5 m)/s → 0.

Suppose c is eventually positive and c/s is eventually bounded above. For any eventually legal sample family, (H−c^5 m)/s → 0 holds exactly when (1−v)/s → 0, (v−u)/s → (6/5)^(1/4), and (d₁+d₂)²/s → 0.

Each implication localizes the samples before comparison. On those localized families the finite-cap increment divided by c tends to α/2, as does the corresponding increment of the infima. The bound on c/s transfers the o(s) error between finite and zero cap. The fifth-power radial scaling controls the outer-depth deficit separately. On the unit edge, the profile 10r+4/r³ has a quadratic lower bound above its minimum. The rotated Hessian controls the squared diagonal component. Conversely, the three geometric limits put the sample in that profile's minimum and make the radial and directional costs o(s).

The share and cap may vary. The characterization allows bounded ratios without a ratio limit. Unbounded ratios require a sharper comparison.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedNearMinimizerLocalization.weighted_near_minimizer_localization`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakOuterCurvatureLimit](WeakOuterCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit](WeightedCappedLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedJointCurvatureLimit](WeightedJointCurvatureLimit.md)
