# A relative volume estimate

## Abstract

Volume of near-minimizing Hessian samples at moving-cap contact

**Theorem 1.1 (The volume across cap contact).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSublevelVolume.moving_cap_sublevel_volume`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSublevelVolume.moving_cap_sublevel_volume` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a root ρ of the anchor radial numerator. Let A, D and G₀ denote the positive anchor, radial and directional coefficients of the contact model. Use cap ρ/(1−tW) and weights (1,0,t⁵). The contact point for (t,W) is (0,k), where k=(3B/(2A))^(1/5) and B is the leading gap coefficient. Measure the original depths 0<u<v≤1 by Lebesgue measure and unit directions by arc length of total mass 2π.

For every relative tolerance η>0 there is β>0. For all (t,W) sufficiently close to (0,k) with t>0, choose one sample attaining the Hessian infimum Q. Write (r⋆,q⋆) for its scaled depths, s=q⋆−r⋆ for the slack and μ for the q component of the reduced profile gradient. Here μ≥0, s≥0 and μs=0. Set a=5AD/(5A+D), w=√(ε/a), λ=μw/ε and σ=s/w. The reference volume is 4t³εwπ/√((5A+D)G₀) times the integral of the positive part of 1−v²−λv over v>−σ.

For every 0<ε<β, the volume of the actual samples with H<Q+εt² lies between (1−η)₊ and (1+η) times the reference volume.

In scaled depths, center the normal displacement at the optimum and complete the square in the tangential displacement. This change of variables preserves area. Integrate the elliptical transverse slices and use v=(q−r−s)/w. The depth reconstruction has absolute determinant 2t². The two allowed arcs yield the angular density 2t/√(1−t²b²) for the normalized determinant b.

The joint depth and direction estimate sandwiches actual samples between model sublevels at slightly different thresholds. Contraction toward the attained sample preserves the feasible half-space and multiplies model volume by the cube of the contraction factor. This comparison controls the relative error uniformly, including when the scaled multiplier grows.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSublevelVolume.moving_cap_sublevel_volume`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactJointDirection](ContactJointDirection.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile](ContactProfile.md)
