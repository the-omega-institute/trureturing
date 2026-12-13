# Exact minimum on the unit circle

## Abstract

Directional minimization in the scaled weak-gap coordinates

**Theorem 1.1 (Exact directional minimum and its equality cases).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDirectionReduction.reduced_joint_profile_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDirectionReduction.reduced_joint_profile_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c∈(0,1) be a radial root, t>0, and r>0. Use weights (1,0,t⁵) and a feasible depth pair (1−tq−tr,1−tq+tr) in the cap-one triangle. Suppose the mean diagonal exceeds the gap diagonal of the Hessian by D>0.

The mixed entry is B=t² times the smooth scaled mixed entry near the collision with r>0. The exact directional gain is E=2B²/(√(D²+4B²)+D). The unit direction d⋆ has mean and gap coordinates proportional to (−B,D+E), with the gap coordinate positive. Its Hessian equals the collision curvature plus t² times the reduced joint profile. All unit directions have Hessian at least this value, with equality precisely at d⋆ and −d⋆.

The relation E(D+E)=B² makes the gap above the minimum a positive multiple of the square of a linear form in the two direction coordinates. The null line meets the unit circle at those two points. Substitution of the scaled mixed entry leaves the gain divisible by t⁴.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDirectionReduction.reduced_joint_profile_exact`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization](BoundaryDepthOptimization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SignedDirectionGain](SignedDirectionGain.md)
