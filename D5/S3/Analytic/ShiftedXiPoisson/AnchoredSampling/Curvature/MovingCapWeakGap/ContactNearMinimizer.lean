/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactNearMinimizer
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactNearMinimizer
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: Actual Hessian excess controls the scaled depth errors near moving-cap contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactMultiplier
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactValueLoss

/-! Quantitative depth error around the actual attained Hessian minimum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer

open Filter Set Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactValueLoss

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open JointDirectionReduction MovingCapWeakGap.ContactDeficit MovingCapWeakGap.ContactMultiplier

set_option maxHeartbeats 1000000 in
private theorem moving_cap_exact_depth_error {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∀ η > 0, ∃ R > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧
          ∀ z ∈ Metric.ball (k,k) R, z.1 ≤ z.2 →
            ∃ dStar, (depths (p.1,z),dStar) ∈ cappedUnitDirections ∧
              (∀ d, (depths (p.1,z),d) ∈ cappedUnitDirections →
                H p (depths (p.1,z),dStar) ≤ H p (depths (p.1,z),d)) ∧
              |(H p (depths (p.1,z),dStar)-Q p)/p.1^2 - μ*(z.2-z.1) -
                (5*A*(z.1-x.1)^2+D*(z.2-x.2)^2)| ≤ η*((z.1-x.1)^2+(z.2-x.2)^2) := by
  intro A D k H Q η hη
  obtain ⟨hρ,_,_,_,hk,_,_,_,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨S,hS,hTaylor⟩ := moving_profile_taylor_uniform hRoot (k := k) rfl hη
  obtain ⟨T,hT,hRed⟩ := moving_reduced_minimizer hRoot (k := k) rfl
  obtain ⟨_,_,_,_,_,hAttain,hMultiplier⟩ := moving_cap_contact_multiplier hRoot
  specialize hMultiplier 1 zero_lt_one
  let o : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let lift (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  let sep (v : (ℝ × ℝ) × (ℝ × ℝ)) := jointSeparation (capAt rho v.1) (v.1.1,v.2)
  obtain ⟨_,hSepC,hSepPos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
  have hLift : ContinuousAt lift o := by unfold lift; fun_prop
  have hSep : ContinuousAt sep o :=
    (show ContinuousAt ((fun p : ℝ × ℝ × ℝ × ℝ => jointSeparation (movingCap rho p)
      (p.1,p.2.2)) ∘ lift) o from hSepC.continuousAt.comp_of_eq hLift rfl)
  have hGeom : ∀ᶠ v : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 o,
      0 < v.2.1 ∧ v.1.1*(v.2.1+v.2.2) < 1 := by
    have h : ContinuousAt (fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.1.1*(v.2.1+v.2.2)) o :=
      by fun_prop
    exact ((continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hk)).and
      (h.eventually (Iio_mem_nhds (show o.1.1*(o.2.1+o.2.2)<1 by simp [o])))
  obtain ⟨U,hU,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    (hGeom.and (hSep.eventually (Ioi_mem_nhds (show 0 < sep o from hSepPos))))
  let R := min S (min T U)
  have hR : 0 < R := lt_min hS (lt_min hT hU)
  have hRS : R ≤ S := min_le_left _ _
  have hRT : R ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hRU : R ≤ U := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,hR,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0,k) hR,capAt_admissible (k := k) hρ,
    hRed R ⟨hR,hRT⟩,hAttain,hMultiplier] with p hp hCap hRedP hAttainP hMultiplierP
  intro ht
  obtain ⟨y,hy,hyQ,_⟩ := hAttainP ht
  let F (z : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,z)
  let x := scaledDepth p.1 y.1
  let μ := (movingGradient rho (p,x)).2
  obtain ⟨hx,hQ,_⟩ := hRedP ht y hy hyQ
  obtain ⟨hμ,hComp,hGrad,_,_,_⟩ := hMultiplierP ht y hy hyQ
  refine ⟨y,hy,hyQ,hμ,hComp,?_⟩
  intro z hz hzFeas
  have hGeomZ := hBox (p,z) (by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hp).trans_le hRU) ((Metric.mem_ball.mp hz).trans_le hRU))
  have hDepth := depthTriangle_of_scaled ht hGeomZ.1.1 hzFeas hGeomZ.1.2
  have hProd : capAt rho p*(1-p.1*p.2) = rho := div_mul_cancel₀ _ hCap.2.ne'
  obtain ⟨hUnit,hValue,hMin⟩ := reduced_moving_exact hCap.1 ht hCap.2 hρ.2 hProd hRoot
    hGeomZ.1.1 hDepth hGeomZ.2
  refine ⟨movingJointDirection rho (capAt rho p) p.2 (p.1,z),⟨hDepth,hUnit⟩,?_,?_⟩
  · intro d hd
    exact hValue.trans_le (hMin d hd.2).1
  have hFraction : (H p (depths (p.1,z),movingJointDirection rho (capAt rho p) p.2 (p.1,z)) - Q p) /
      p.1^2 = F z-F x := by
    let base := diagonalCurvature (capAt rho p) (1-p.1*p.2)
    change Q p = base + p.1^2*F x at hQ
    change H p (depths (p.1,z),movingJointDirection rho (capAt rho p) p.2 (p.1,z)) =
      base + p.1^2*F z at hValue
    rw [hQ,hValue]
    field_simp [ht.ne']
    ring
  have hLinear : fderiv ℝ F x (z-x) = μ*(z.2-z.1) := by
    let L := fderiv ℝ F x
    have hD (v : ℝ × ℝ) : L v = v.1*L (1,0)+v.2*L (0,1) := by
      have hSplit : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • (0,1) := by ext <;> simp
      nth_rw 1 [hSplit]
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change L (1,0) = -μ at hGrad
    have hM : L (0,1) = μ := rfl
    change μ*(x.1-x.2) = 0 at hComp
    rw [hD,hGrad,hM]
    simp only [Prod.fst_sub,Prod.snd_sub]
    linarith only [hComp]
  have hErr := hTaylor p (Metric.ball_subset_ball hRS hp) x (Metric.ball_subset_ball hRS hx.1)
    z (Metric.ball_subset_ball hRS hz)
  change |F z - F x - fderiv ℝ F x (z-x) -
    (5*A*(z.1-x.1)^2+D*(z.2-x.2)^2)| ≤ η*((z.1-x.1)^2+(z.2-x.2)^2) at hErr
  rw [hFraction]
  rwa [hLinear] at hErr

set_option maxHeartbeats 1000000 in
/-- The minimized directional excess has a uniform depth expansion around the attained optimizer.
The Hessian excess of any sufficiently near-minimizing sample bounds its depth error. -/
theorem moving_cap_near_minimum_depth_error :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∀ η > 0, ∃ R > 0, ∃ α > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧
          (∀ z ∈ Metric.ball (k,k) R, z.1 ≤ z.2 →
            ∃ dStar, (depths (p.1,z),dStar) ∈ cappedUnitDirections ∧
              (∀ d, (depths (p.1,z),d) ∈ cappedUnitDirections →
                H p (depths (p.1,z),dStar) ≤ H p (depths (p.1,z),d)) ∧
              |(H p (depths (p.1,z),dStar)-Q p)/p.1^2 - μ*(z.2-z.1) -
                (5*A*(z.1-x.1)^2+D*(z.2-x.2)^2)| ≤ η*((z.1-x.1)^2+(z.2-x.2)^2)) ∧
          ∀ sample ∈ cappedUnitDirections, H p sample < Q p + α*p.1^2 →
            let z := scaledDepth p.1 sample.1
            μ*(z.2-z.1) + (5*A-η)*(z.1-x.1)^2+(D-η)*(z.2-x.2)^2 ≤ (H p sample-Q p)/p.1^2 := by
  intro readH rho hRoot A D k H Q η hη
  obtain ⟨R,hR,hError⟩ := moving_cap_exact_depth_error hRoot η hη
  obtain ⟨α,hα,hLoc⟩ := moving_sublevels_localize_proportional hRoot R hR
  refine ⟨R,hR,α,hα,?_⟩
  filter_upwards [hError,hLoc] with p hErrorP hLocP
  intro ht
  obtain ⟨y,hy,hyQ,hμ,hCompl,hFor⟩ := hErrorP ht
  refine ⟨y,hy,hyQ,hμ,hCompl,hFor,?_⟩
  intro sample hs hsNear
  let x := scaledDepth p.1 y.1
  let μ := (movingGradient rho (p,x)).2
  let z := scaledDepth p.1 sample.1
  have hz := hLocP ht sample hs hsNear
  have hzFeas := scaledDepth_feasible ht hs.1
  obtain ⟨dStar,_,hMin,hApprox⟩ := hFor z hz hzFeas
  have he : depths (p.1,z) = sample.1 := scaledDepth_inverse ht.ne' _
  have hCmp : H p (depths (p.1,z),dStar) ≤ H p sample := by
    have hh := hMin sample.2 (by rwa [he])
    simpa only [he,Prod.mk.eta] using hh
  have hRel := div_le_div_of_nonneg_right (sub_le_sub_right hCmp (Q p)) (sq_nonneg p.1)
  have hLower := (abs_le.mp hApprox).1
  change -(η*((z.1-x.1)^2+(z.2-x.2)^2)) ≤
    (H p (depths (p.1,z),dStar)-Q p)/p.1^2 - μ*(z.2-z.1) -
      (5*A*(z.1-x.1)^2+D*(z.2-x.2)^2) at hLower
  change μ*(z.2-z.1) + (5*A-η)*(z.1-x.1)^2+(D-η)*(z.2-x.2)^2 ≤ (H p sample-Q p)/p.1^2
  nlinarith only [hLower,hRel]

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer
