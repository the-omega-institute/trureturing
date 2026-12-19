# Extension across zero scale

## Abstract

Smooth normalized objective for a moving cap

**Theorem 1.1 (The smooth moving-cap profile and its zero-scale value).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile.moving_joint_profile_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile.moving_joint_profile_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let 0<ρ<1 and r≠0. Use time, offset, scaled half-gap, and mean deficit coordinates (t,W,r,q), with cap c=ρ/(1−tW). The reduced profile movingJointProfile and the mean-minus-gap separation are both C³ at (0,W,r,q). The separation is positive there.

At zero scale the profile is Ar²+b/r³+D(q−W)², where A=anchorScaleCoefficient(ρ,1), b=leadingGap(ρ,1), and D=radialCoefficient(ρ,ρ,1).

At a radial root and feasible positive scale, subtract the collision curvature at 1−tW before dividing by t². The rational anchor formula and the regularized outer residue extend jointly in cap and depths. The mixed entry is divisible by t², so the directional gain divided by t² extends with another factor of t².

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile.moving_joint_profile_extension`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization](../BoundaryDepthOptimization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDirectionReduction](../JointDirectionReduction.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SignedDirectionGain](../SignedDirectionGain.md)
