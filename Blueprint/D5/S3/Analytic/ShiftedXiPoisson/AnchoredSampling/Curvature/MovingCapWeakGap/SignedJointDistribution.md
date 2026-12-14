# The joint law at moving-cap contact

## Abstract

Joint conditional law for the depth pair and signed direction

**Theorem 1.1 (Joint conditional sampling near the attained minimum).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/SignedJointDistribution.moving_cap_signed_joint_distribution`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/SignedJointDistribution.moving_cap_signed_joint_distribution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a radial root ρ, cap ρ/(1−tW), and weights (1,0,t⁵). For each η>0 there are β>0 and a neighborhood of (0,k). At each point there with t>0, one attaining minimizer of value Q works for every 0<ε<β. Its scaled depths are (r⋆,q⋆), its unit direction is d⋆, and its multiplier μ is the q partial derivative of the reduced profile at (r⋆,q⋆). We have μ≥0, q⋆−r⋆≥0 and μ(q⋆−r⋆)=0.

Condition Lebesgue measure on the original ordered depths and full-circle arc length on H<Q+εt². Read each sample as (r,q,b), with (r,q) the scaled depth coordinates and b=det(d⋆,d)/t. The reference is Lebesgue measure restricted to r≤q and μ(q−r)+A(r−r⋆)²+D(q−q⋆)²+Gb²<ε, with A=5 times the anchor scale coefficient, D the radial coefficient and G the joint separation coefficient at (0,k,k). Both masses are positive and finite. After normalization, the probability difference on every Borel event is at most η.

At a supported angular coordinate |tb|<1, reflection θ↦π−θ preserves sin θ and gives the same restricted arc length on the two inverse branches. This works for measurable angular sections of joint events. The depth Jacobian and angular density bound the measures of all such cuts. The comparison sublevels give common lower and upper measures, and contraction controls the ratio of their masses. Thus probability control is uniform even when the mass of the conditioning set tends to zero.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/SignedJointDistribution.moving_cap_signed_joint_distribution`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlackDistribution](ContactSlackDistribution.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSublevelVolume](ContactSublevelVolume.md)
