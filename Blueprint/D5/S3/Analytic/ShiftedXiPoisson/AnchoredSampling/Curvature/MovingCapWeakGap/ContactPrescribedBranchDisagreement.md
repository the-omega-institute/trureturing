# When the two inverse angles give different decisions

## Abstract

Prescribed thresholds for the moving-cap Hessian

**Theorem 1.1 (Positive-volume disagreement at a prescribed threshold).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactPrescribedBranchDisagreement.moving_cap_contact_prescribed_branch_disagreement`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactPrescribedBranchDisagreement.moving_cap_contact_prescribed_branch_disagreement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the radial root and its contact split k, and set W=k. Use the moving cap and weights (1,0,t⁵). There are a positive β and a common small positive scale range for every unit reference direction. At any threshold strictly bracketed by two unit-direction Hessian values at one feasible depth, the two branch gates differ on a set of positive volume. The same conclusion holds at Q+εt² for every 0<ε<β.

Move a bracketing depth into the strict interior while preserving both inequalities. At fixed cap the directional Hessian is real analytic in depth on a convex rational domain. The midpoint disagreement theorem supplies a nonzero reflection contrast, so analyticity gives another nonzero contrast in the open set of bracketing depths.

In doubled angles the two branch values have opposite sine terms. A point on the upper unit semicircle separates any threshold strictly inside the spectral interval when the sine coefficient is nonzero. The strict crossing persists in an open neighborhood of the scaled depth and angle chart.

The direction perpendicular to an attaining direction supplies the uniform upper bracket at the same depth. The lower bracket is the attained infimum Q. A quantitative lower bound on the disagreement volume remains open.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactPrescribedBranchDisagreement.moving_cap_contact_prescribed_branch_disagreement`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreement](ContactBranchDisagreement.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactJointDirection](ContactJointDirection.md)
