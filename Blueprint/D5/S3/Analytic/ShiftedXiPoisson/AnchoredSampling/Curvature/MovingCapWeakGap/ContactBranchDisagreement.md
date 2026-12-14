# Two feasible depths and a separating threshold

## Abstract

Different angular branch decisions in the moving-cap Hessian

**Theorem 1.1 (Positive-volume disagreement).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreement.moving_cap_contact_branches_disagree`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreement.moving_cap_contact_branches_disagree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a radial root and the associated positive contact split k. Set W=k and use the moving cap and weights (1,0,t⁵). For each h>0, all sufficiently small positive scales work for every unit reference direction. At signed readout b=1, the inverse angles give different Hessian values at one of the scaled depth pairs (k,k+h) and (k,k+2h).

The midpoint of the two values lies strictly above the capped infimum. At that threshold the two branch gates have a symmetric difference of positive Lebesgue measure. Their strict inequalities persist around the selected interior point.

At the two depths the Hessian diagonal differences converge to the same positive value. The leading mixed entries differ after rescaling by t². Consequently the two Hessian matrices have a nonzero commutator. If reflection about a given reference direction preserved both sampled values, that direction would be an eigenvector of both matrices.

The selected threshold depends on scale and reference direction. Disagreement at a prescribed threshold and a uniform volume lower bound remain open.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreement.moving_cap_contact_branches_disagree`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSignedDensity](ContactSignedDensity.md)
