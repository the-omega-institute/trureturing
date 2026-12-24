# Angle bounds and threshold existence

## Abstract

The balance and crossing equations constrain the angles, and the threshold equation has a witness in a strict interval.

**Theorem 1.1 (Bounds from the balance and crossing equations).**

Lean statement: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles.angle_facts_of_balance_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles.angle_facts_of_balance_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tirasan Khandhawit (2026). *Minimum-Area Convex Hulls of Three Objects and Moser's Worm Problem*. DOI: [10.48550/arXiv.2612.00211](https://doi.org/10.48550/arXiv.2612.00211). URL: <https://arxiv.org/abs/2612.00211v1>.

*Commentary.*

Suppose 0 < a < 1, 0 < θ < π/6, and 0 < φ < π/2. If θ satisfies the balance equation (37) and φ satisfies the crossing equation 2 sin φ = cos(π/6 − (φ − θ)), then 0 < θ < π/12, θ < φ < π/6, and tan φ > 1/2.

**Theorem 1.2 (Existence of an admissible threshold triple).**

Lean statement: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles.threshold_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles.threshold_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tirasan Khandhawit (2026). *Minimum-Area Convex Hulls of Three Objects and Moser's Worm Problem*. DOI: [10.48550/arXiv.2612.00211](https://doi.org/10.48550/arXiv.2612.00211). URL: <https://arxiv.org/abs/2612.00211v1>.

*Commentary.*

There are a, θ, and φ with 15/32 < a < 1/2, 0 < θ < π/6, and θ < φ < π/6 that satisfy (37), the crossing of (41) and (42), and (44). Equation (44) equates the weighted rectangle expression to cos(π/6 − θ)/4. Along the balance and crossing angles, the difference of these two expressions is continuous and has opposite signs at the endpoints.

**Theorem 1.3 (Strict bounds for every admissible threshold parameter).**

Lean statement: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles.threshold_parameter_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles.threshold_parameter_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tirasan Khandhawit (2026). *Minimum-Area Convex Hulls of Three Objects and Moser's Worm Problem*. DOI: [10.48550/arXiv.2612.00211](https://doi.org/10.48550/arXiv.2612.00211). URL: <https://arxiv.org/abs/2612.00211v1>.

*Commentary.*

Assume 1/3 ≤ a < 1, 0 < θ < π/6, and θ < φ < π/6, with the balance, crossing, and threshold equations satisfied. Then 15/32 < a < 1/2. The threshold difference is strictly increasing on the admissible parameter interval, so this parameter agrees with the existence witness.

## References

- Truth anchor: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles.angle_facts_of_balance_crossing`
- Truth anchor: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles.threshold_exists`
- Truth anchor: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles.threshold_parameter_bounds`
