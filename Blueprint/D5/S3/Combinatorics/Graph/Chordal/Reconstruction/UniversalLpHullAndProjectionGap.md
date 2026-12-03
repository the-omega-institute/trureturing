# Hull radii and the projection gap

## Abstract

Hull centers of finite predecessor clouds control the residuals of skew gains on a chordal graph.

**Theorem 1.1 (Reconstruction from hull centers).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.chordal_reconstruction_le_four_mul_hull_radius`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.chordal_reconstruction_le_four_mul_hull_radius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a vertical edge the two predecessor clouds share a matched site after translation by the edge gain. On a horizontal edge the smaller predecessor set supplies convex weights that can be transferred to the larger cloud. With cloud radii at most twice the given radius, the resulting edge cap is four times that radius.

**Theorem 1.2 (The powered hull-radius bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/BasicRadius.exists_lp_hull_center_le_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/BasicRadius.exists_lp_hull_center_le_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dimension controls the size of the reduced cloud. The weighted pair estimate then bounds the powered radius of a center in the original convex hull.

**Theorem 1.3 (The dimension-dependent chordal cap).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.lp_chordal_reconstruction_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.lp_chordal_reconstruction_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Convex separation reduces the hull-radius estimate to a bound for weighted pair costs on at most one more site than the dimension. For powers between one and two, the coordinate bound gives a reconstruction cap for every finite chordal graph.

**Theorem 1.4 (Strict improvement below exponent two).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.lp_chordal_reconstruction_strict_lt_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.lp_chordal_reconstruction_strict_lt_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For powers strictly between one and two, a scalar deficit controls the error from rounding centered coordinates to two magnitudes. Appending a constant column produces a square sign matrix. In orders at least six that are not divisible by four, the squared correlations force a Gram error exceeding the rounding allowance.

**Theorem 1.5 (A hull-radius saving above exponent two).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SuperquadraticRadius.lp_hull_radius_saving_gt_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SuperquadraticRadius.lp_hull_radius_saving_gt_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cosine integral and the least site weight sharpen the powered pair-cost estimate. Optimizing the resulting rational function gives the hull-radius coefficient. The saving is strict for positive diameter.

**Theorem 1.6 (A quantitative hull-radius saving).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SubquadraticCloud.lp_hull_radius_saving_lt_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SubquadraticCloud.lp_hull_radius_saving_lt_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The parity obstruction on the augmented sign matrix forces a positive deficit in the powered circumradius. The saving is proportional to the product of the distances from the two endpoint exponents, divided by 280 times the square of the number of padded sites.

**Theorem 1.7 (The exact ell-one projection constant).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/L1Projection.l1_absProjConst_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/L1Projection.l1_absProjConst_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite sign embedding is an isometry. The uniform signed synthesis is a left inverse by the sign covariance identity. Its upper bound agrees with the trace lower bound, and the common value is the central-binomial expression for the first absolute sign moment.

**Theorem 1.8 (An absolute sign moment from the second and fourth moments).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SignMean.signMean_fourth_moment_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SignMean.signMean_fourth_moment_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Averaging over one sign at a time gives the exact second and fourth moments. Cauchy–Schwarz bounds the fourth moment in terms of the second and then bounds the first absolute moment from below.

**Theorem 1.9 (Reconstruction below the absolute projection constant).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.lp_chordal_strictly_below_absProjConst`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.lp_chordal_strictly_below_absProjConst` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The absolute projection constant is evaluated in the space of bounded functions on the dual unit ball. Coordinatewise Hahn–Banach transfers every projection on this superspace to any other isometric superspace with a weakly smaller norm.

The trace of a left inverse gives a lower bound from finite sign evaluations. Their absolute first moment is bounded below by the all-ones sign mean and by the fourth-moment inequality. Interpolation gives a strict comparison with the chordal cap in every dimension at least 23, including both endpoint exponents.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/BasicRadius.exists_lp_hull_center_le_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/L1Projection.l1_absProjConst_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SignMean.signMean_fourth_moment_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SubquadraticCloud.lp_hull_radius_saving_lt_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SuperquadraticRadius.lp_hull_radius_saving_gt_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.chordal_reconstruction_le_four_mul_hull_radius`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.lp_chordal_reconstruction_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.lp_chordal_reconstruction_strict_lt_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap.lp_chordal_strictly_below_absProjConst`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/Perturbation](FiniteHeight/Perturbation.md)
