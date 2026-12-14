# Conditional sampling on the active side

## Abstract

Full joint conditional law below moving-cap contact

**Theorem 1.1 (Exact distance between the reference laws).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactJointDistribution.active_joint_reference_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactJointDistribution.active_joint_reference_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For α≥0 let Kα consist of (Z,X,Y) with Z≥0 and X²+Y²+Z+αZ²<1. Write s=2/(1+√(1+4α)), so s+αs²=1. The law on Kα and the law on K0 use normalized Lebesgue measure. Their maximum absolute probability difference over Borel events is αs²(3−s)/3, attained at K0∖Kα. The error is at most 2α/3, and its ratio to α tends to 2/3 as α decreases to zero.

At slack Z=z the circular slice has area π(1−z−αz²) for 0≤z≤s and zero area above s. Integrating gives total mass πs(4−s)/6. Restriction to the smaller region bounds all normalized event differences by the outer shell probability.

**Theorem 1.2 (The normalized law of the physical samples).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactJointDistribution.moving_cap_active_joint_distribution`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactJointDistribution.moving_cap_active_joint_distribution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ solve 40−76ρ+53ρ²−24ρ³=0. Use cap c=ρ/(1−tW) and weights (1,0,t⁵). Put k=(3L/(2α₀))^(1/5), where L is the leading gap and α₀ is the anchor scale coefficient at (ρ,1). Let Q be the infimum of the directional Hessian over ordered depths 0<u<v≤1 and unit directions. There is a contact curve W⋆ with W⋆(0)=k that is twice continuously differentiable at 0. On the active side d=W⋆(t)−W>0. Near (0,k) with t>0, attaining minimizers have a common depth pair. Its upper depth equals 1 exactly when W≤W⋆(t). Set A=5α₀, D equal to the radial coefficient at (ρ,ρ,1), C=A+D and a=AD/C. At the chosen optimizer the scaled depths satisfy r⋆=q⋆. The q partial derivative μ of the moving reduced profile at that optimizer satisfies μ≥ad.

Sample with ordered-depth Lebesgue measure times full-circle arc length and condition on H<Q+εt². For depths u,v and unit direction e, observe r=(v−u)/(2t), q=(1−(u+v)/2)/t and b=det(e⋆,e)/t using the attaining direction e⋆. Map (r,q,b) to Z=μ(q−r)/ε, X=√(C/ε)(r−r⋆+(D/C)(q−r)) and Y=√(G/ε)b. Here G is the joint separation at (0,k,k) for radial parameter ρ. The affine change is bijective, with absolute Jacobian J equal to (μ/ε)√(C/ε)√(G/ε). The moving reference restricts Lebesgue measure to r≤q and μ(q−r)+A(r−r⋆)²+D(q−q⋆)²+Gb²<ε. Its pushforward is J⁻¹ times Lebesgue measure on Kα with α=aε/μ². Normalizing cancels J⁻¹.

For every η>0 a positive threshold ceiling and a neighborhood of contact work for every t>0 on the active side. One attaining minimizer at each parameter point serves all positive thresholds below the ceiling. The physical and both reference masses are finite and positive. For every Borel event, the absolute probability difference is at most η against the normalized law on Kα, and at most η+αs²(3−s)/3 against the law on K0. The latter error is also at most η+2α/3 and η+2ε/(3ad²). Here s=2/(1+√(1+4α)) and α=λ⁻² with λ=μ/√(aε). The criterion λ≥1 is equivalent to ε≤μ²/a, so ε≤ad² suffices. On the shell K₀∖Kα, the clipped probability is zero, the fixed probability is Δ=αs²(3−s)/3, and the physical probability lies in [0,min(1,η)]. The fixed probability minus the physical probability lies in [Δ−min(1,η),Δ]. Its absolute value is at least max(0,Δ−η) and at most max(Δ,min(1,η)−Δ).

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactJointDistribution.active_joint_reference_distance`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactJointDistribution.moving_cap_active_joint_distribution`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactMultiplier](ContactMultiplier.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/SignedJointDistribution](SignedJointDistribution.md)
