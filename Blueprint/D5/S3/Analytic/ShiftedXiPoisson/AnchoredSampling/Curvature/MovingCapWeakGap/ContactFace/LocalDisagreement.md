# Positive local volume between the two thresholds

## Abstract

Reflected disagreement near the upper cap face

**Theorem 1.1 (Local positive measure above contact).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/LocalDisagreement.moving_cap_positive_disagreement_near_face_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/LocalDisagreement.moving_cap_positive_disagreement_near_face_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a radial root ρ and its contact center k. A sufficiently small uniform window in t and w has a common scaled depth x for all capped Hessian attainers. Above the actual contact curve, the fixed-reference excess E and the direction-optimized excess F attain their minima on a common closed face interval I centered at k. Let r_F be the unique interior minimizer of F.

For every attaining reference and every s>0 with min_I F<s²<min_I E, take the two reflected strict gates at Hessian cutoff Q+t²s². Their symmetric difference has positive Lebesgue volume in the signed chart within every positive-radius depth neighborhood of (r_F,r_F). Here Q is the attained capped Hessian infimum.

An antipodal representative of the minimizing sample axis at r_F lies inside |tb|<1. The positive rotated diagonal separation puts the average of the reflected values above the cutoff. One value is below it. Both strict inequalities persist through a perturbation to feasible interior depths, where an open patch gives the claimed positive volume.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/LocalDisagreement.moving_cap_positive_disagreement_near_face_minimum`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/GlobalDirectionGain](../../GlobalDirectionGain.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementVolume](../ContactBranchDisagreementVolume.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/AngularThreshold](AngularThreshold.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/UpperFaceMinimum](UpperFaceMinimum.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactOptimizerInvariantLaw](../ContactOptimizerInvariantLaw.md)
