# A limit at fixed scaled excess

## Abstract

Leading volume coefficient for angular branch disagreement

**Theorem 1.1 (Positive limit in the signed coordinates).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementCoefficient.moving_cap_contact_branch_disagreement_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementCoefficient.moving_cap_contact_branch_disagreement_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a root ρ of anchorRadialNumerator and set A=anchorScaleCoefficient(ρ,1), B=leadingGap(ρ,1), D=radialCoefficient(ρ,ρ,1) and k=(3B/(2A))^(1/5). Use the nominal offset W=k, cap ρ/(1−tk) and weights (1,0,t⁵). The capped infimum Q is attained for all sufficiently small positive t.

For each sufficiently small fixed ε>0, choose any attaining reference direction at every sufficiently small t>0. The disagreement set Eₜ has 0<r≤q, t(r+q)<1 and |tb|<1. At the restored depths (1−t(q+r),1−t(q−r)), exactly one of the directions at arcsin(tb) and π−arcsin(tb) relative to the attainer has Hessian strictly below Q+εt². Write F(r,q)=A(r²−k²)+D(q−k)²+B/r³−B/k³, C(r,q)=−rρ(q−k)(−76+106ρ−72ρ²)/(2(1−ρ)²), and G=jointSeparation(ρ,(0,k,k)).

Let f(r,q) equal 4|C(r,q)|/G on 0<r≤q and F(r,q)<ε, and equal zero elsewhere. The Lebesgue volume of Eₜ divided by t tends to the strictly positive integral ∫ f(r,q) dr dq. Let fₜ(r,q) be the Lebesgue measure of {b : (r,q,b) ∈ Eₜ} divided by t. The density f is integrable, and fₜ is integrable for all sufficiently small t>0. Then ∫ |fₜ(r,q)−f(r,q)| dr dq tends to zero. Both limits hold for every attaining choice.

Fix a feasible depth with ε−F>0. For all sufficiently small positive t, squaring the reflected threshold gives a quadratic in b². The difference of the positive square roots of its endpoints gives half the slice length. For negative limiting margin the slice is eventually empty. The level F=ε has at most two q-values over each r and therefore zero depth measure. Localization and the linear slice bound dominate both the normalized slice lengths and their absolute errors by integrable functions. The lower volume bound gives strict positivity of the limiting integral.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementCoefficient.moving_cap_contact_branch_disagreement_coefficient`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementVolume](ContactBranchDisagreementVolume.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactOptimizerInvariantLaw](ContactOptimizerInvariantLaw.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ReflectedQuadraticSlice](ReflectedQuadraticSlice.md)
