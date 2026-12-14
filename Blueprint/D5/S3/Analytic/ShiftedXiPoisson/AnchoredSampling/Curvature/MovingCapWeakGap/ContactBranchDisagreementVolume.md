# Linear scale dependence at a fixed scaled threshold

## Abstract

Volume of angular branch disagreement in the moving-cap Hessian

**Theorem 1.1 (Two-sided bounds at fixed excess).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementVolume.moving_cap_contact_branch_disagreement_volume`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementVolume.moving_cap_contact_branch_disagreement_volume` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the radial root, nominal offset W=k, moving cap and weights (1,0,t⁵). For each sufficiently small fixed ε>0, there are positive constants such that the volume of the symmetric difference of the two strict angular gates in |tb|<1 at Q+εt² lies between those constants times t, with Q the attained capped infimum. Every attaining reference direction works for all sufficiently small positive t.

In the signed chart the common even term is quadratic in b. The odd term carries an additional factor of t after the Hessian gap is divided by t². Localization keeps feasible accepted depths in a bounded region where the normalized mixed term is bounded and the separation of diagonal terms is positive.

A strictly feasible depth patch has its normalized reference excess below ε and its normalized mixed entry bounded away from zero. Each slice of this patch contains an interval with length bounded below by a positive constant times t. Integration in the depth coordinates gives the volume bounds.

The volume is Lebesgue measure in the scaled depth and signed-angle coordinates. The constants and small-scale range may depend on ε. The leading coefficient of the volume as t tends to zero remains open.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementVolume.moving_cap_contact_branch_disagreement_volume`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreement](ContactBranchDisagreement.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactOptimizerInvariantLaw](ContactOptimizerInvariantLaw.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactPrescribedBranchDisagreement](ContactPrescribedBranchDisagreement.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ReflectedQuadraticSlice](ReflectedQuadraticSlice.md)
