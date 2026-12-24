# A weighted half-ellipse at contact

## Abstract

Small-excess asymptotics of the disagreement coefficient

**Theorem 1.1 (The small-excess coefficient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchSmallExcess.moving_cap_branch_disagreement_small_excess`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchSmallExcess.moving_cap_branch_disagreement_small_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a root ρ of anchorRadialNumerator. Write A=anchorScaleCoefficient(ρ,1), B=leadingGap(ρ,1), D=radialCoefficient(ρ,ρ,1), k=(3B/(2A))^(1/5) and G=jointSeparation(ρ,(0,k,k)). Let F(r,q)=A(r²−k²)+D(q−k)²+B/r³−B/k³ and C(r,q)=−rρ(q−k)(−76+106ρ−72ρ²)/(2(1−ρ)²).

Let K(ε) be the depth integral of 4|C(r,q)|/G over 0<r≤q with F(r,q)<ε. As ε tends to zero through positive values, K(ε)/ε^(3/2) tends to the positive value 16k/(3G√(5A)).

For the volume interpretation use the cap ρ/(1−tk), weights (1,0,t⁵), and the frame of a direction attaining the capped Hessian infimum Q. Let E(t,ε) be the disagreement set of the two inverse-angle gates at Q+εt² in the signed (r,q,b) chart. There exists β>0 such that for each fixed 0<ε<β and every eventually attaining reference family, vol(E(t,ε))/t tends to K(ε) as t tends to zero through positive values. The small-excess limit evaluates that coefficient as ε tends to zero.

The stationary balance 2Ak⁵=3B factors the radial excess as A(r−k)² times 1+(6kr²+4k²r+2k³)/(3r³). This factor is at least one on r>0 and tends to five as r approaches k. The radial-root equation gives |C(r,q)|=2Dr|q−k| on r>0.

Set r=k+√ε u and q=k+√ε v. The area factor is ε and the weight contributes another √ε. The limiting region is u≤v and 5Au²+Dv²<1. A fixed rectangle contains the scaled support, and the ellipse boundary has zero area. Central inversion splits the even weight |v| equally across u=v. Its integral on the half-ellipse is 2/(3D√(5A)), giving the stated limit.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchSmallExcess.moving_cap_branch_disagreement_small_excess`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementCoefficient](ContactBranchDisagreementCoefficient.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
