/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/ContactRatio
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The quotient of the stationary depth separation by the contact gap is twice differentiable. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ProfileRegularity
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ContactRatio
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ProfileRegularity


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral

section
open Set Filter Topology Real
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve (diagonalMap_invertible)

noncomputable section

private theorem moving_gradient_smooth_three {rho w r q : ℝ} (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (movingGradient rho) ((0,w),(r,q)) := by
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((0,w),(r,q))
  let lift (v : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ :=
    (v.1.1.1,v.1.1.2,v.2)
  have hLift : ContDiffAt ℝ 4 lift (p₀,p₀.2) := by unfold lift; fun_prop
  have hF := (moving_joint_profile_smooth_four (w := w) (q := q) hrho hr).1
  have hF' : ContDiffAt ℝ 4
      (Function.uncurry (fun (p : (ℝ × ℝ) × (ℝ × ℝ)) x => movingJointProfile rho (p.1.1,p.1.2,x)))
      (p₀,p₀.2) :=
    (show ContDiffAt ℝ 4 (movingJointProfile rho ∘ lift) (p₀,p₀.2) from hF.comp (p₀,p₀.2) hLift)
  have hGrad := hF'.fderiv (m := 3) contDiffAt_snd (by norm_num)
  exact (hGrad.clm_apply contDiffAt_const).prodMk (hGrad.clm_apply contDiffAt_const)

theorem stationary_contact_germ_three {rho k : ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) :
    ContDiffAt ℝ 3 x (0,k) := by
  obtain ⟨hρ,hA,_,hD,hk₀,_,hMap,_,_⟩ := moving_stationary_branch hRoot hk
  have hGrad₀ : movingGradient rho ((0,k),(k,k)) = 0 := by
    simpa only [hx₀] using hStat.self_of_nhds
  have hG : ContDiffAt ℝ 3 (movingGradient rho) ((0,k),(k,k)) :=
    moving_gradient_smooth_three hρ hk₀.ne'
  have hInv : (fderiv ℝ (movingGradient rho) ((0,k),(k,k)) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
    rw [hMap]
    exact diagonalMap_invertible (mul_ne_zero (by norm_num) hA.ne')
      (mul_ne_zero (by norm_num) hD.ne')
  let branch := hG.implicitFunction (by norm_num) hInv
  have hUnique : ∀ᶠ v in 𝓝 ((0,k),(k,k)), movingGradient rho v = 0 ↔ branch v.1 = v.2 := by
    simpa only [hGrad₀] using hG.eventually_apply_eq_iff_implicitFunction (by norm_num) hInv
  have near : Tendsto (fun p : ℝ × ℝ => (p,x p)) (𝓝 (0,k)) (𝓝 ((0,k),(k,k))) := by
    rw [← hx₀]
    exact tendsto_id.prodMk_nhds hx.tendsto
  have hxEq : x =ᶠ[𝓝 (0,k)] branch := by
    filter_upwards [near.eventually hUnique,hStat] with p hu hp
    exact (hu.mp hp).symm
  exact (hG.contDiffAt_implicitFunction (by norm_num) hInv).congr_of_eventuallyEq hxEq


end
end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ContactRatio
