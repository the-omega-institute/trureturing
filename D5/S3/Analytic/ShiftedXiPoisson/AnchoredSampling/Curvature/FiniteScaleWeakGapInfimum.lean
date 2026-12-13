/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapInfimum
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapInfimum
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform relative finite-scale error for the weak-gap Hessian infimum. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization

/-! A relative error bound for the full weak-gap infimum at finite scale. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit AllPathWeakGap

/-- The full Hessian infimum has a relative error linear in cap distance and scale. -/
theorem finite_scale_weak_gap_infimum :
    let readH (input : ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      let (c,t,s,p) := input
      lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) p.1 p.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let P w := sInf (centeredProfile A b D w '' Ioi 0)
    ∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t → s ∈ Icc 0 1 →
      |c-rho|+t < eta →
      let W := (1-rho/c)/t
      let f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => readH (c,t,s,p)
      let Q := sInf (f '' cappedUnitDirections)
      0 < P W ∧
        |(Q-diagonalCurvature c (min 1 (rho/c)))/(t^2*P W)-1| ≤ C*(|c-rho|+t) := by
  intro readH rho hroot A D b P
  exact (FiniteScaleWeakGapLocalization.finite_scale_weak_gap_localization hroot).1

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum
