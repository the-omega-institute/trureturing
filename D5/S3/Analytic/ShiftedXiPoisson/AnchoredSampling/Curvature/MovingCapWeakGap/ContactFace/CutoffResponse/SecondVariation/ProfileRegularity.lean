/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/ProfileRegularity
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Fourth-order regularity of the moving joint profile. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ProfileRegularity

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open JointDirectionReduction
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain (coordinateMixed)
open private anchor_mixed from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private mixedCoefficient from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor

open scoped D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity

open private regularized_hessian_smooth_in_cap from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity
  (moving_outer_diagonal_smooth_four)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity
  (moving_joint_mixed_smooth_four moving_cap_smooth_at_zero_four regularized_hessian_smooth_in_cap_four)

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

private theorem moving_profile_smooth_four {rho r w q : ℝ} (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 4 (movingProfile rho) (0,w,r,q) := by
  let p₀ : ℝ × ℝ × ℝ × ℝ := (0,w,r,q)
  let c := movingCap rho
  let m (p : ℝ × ℝ × ℝ × ℝ) := 1-p.1*p.2.2.2
  let g (p : ℝ × ℝ × ℝ × ℝ) := p.1*p.2.2.1
  let x (p : ℝ × ℝ × ℝ × ℝ) := depths (p.1,p.2.2)
  have hc : ContDiffAt ℝ 4 c p₀ := by
    unfold c movingCap
    fun_prop (disch := norm_num [p₀])
  have hm : ContDiffAt ℝ 4 m p₀ := by unfold m; fun_prop
  have hg : ContDiffAt ℝ 4 g p₀ := by unfold g; fun_prop
  have hx : ContDiffAt ℝ 4 x p₀ := by unfold x depths; fun_prop
  have hC₀ : c p₀ = rho := by simp [c,movingCap,p₀]
  have hm₀ : m p₀ = 1 := by simp [m,p₀]
  have hg₀ : g p₀ = 0 := by simp [g,p₀]
  have hx₀ : x p₀ = (1,1) := by simp [x,depths,p₀]
  let R (p : ℝ × (ℝ × ℝ)) := regularizedHessian (outerResidue p.1) p.2 gapDirection
  have hR : ContDiffAt ℝ 4 R (rho,(1,1)) := (regularized_hessian_smooth_in_cap_four hrho gapDirection).1
  have hR' : ContDiffAt ℝ 4 R (c p₀,x p₀) := by rwa [hC₀,hx₀]
  have hRComp : ContDiffAt ℝ 4 (fun p => R (c p,x p)) p₀ :=
    (show ContDiffAt ℝ 4 (R ∘ fun p => (c p,x p)) p₀ from hR'.comp p₀ (hc.prodMk hx))
  have hD : ContDiffAt ℝ 4 (fun p => radialCoefficient (c p) rho (m p)) p₀ := by
    unfold radialCoefficient U
    fun_prop (disch := norm_num [hC₀,hm₀,hrho.1.ne',(sub_pos.mpr hrho.2).ne'])
  have hA : ContDiffAt ℝ 4 (fun p => CubicDepthInfima.gapSquareCoefficient (c p) (m p,(g p)^2))
      p₀ := by
    unfold CubicDepthInfima.gapSquareCoefficient
    fun_prop (disch := norm_num [hC₀,hm₀,hg₀,(sub_pos.mpr hrho.2).ne'])
  change ContDiffAt ℝ 4 (fun p =>
      p.2.2.1^2*CubicDepthInfima.gapSquareCoefficient (c p) (m p,(g p)^2) +
        (p.2.2.2-p.2.1)^2*radialCoefficient (c p) rho (m p) + R (c p,x p)/p.2.2.1^3) p₀
  fun_prop (disch := simpa [p₀] using pow_ne_zero 3 hr)

open private anchorSeparation_zero_pos smooth_scaledGain from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
  (anchorSeparation outerScaledDiagonal)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
  (meanEntry gapEntry)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (meanDiagonal gapDiagonal D)

theorem moving_joint_profile_smooth_four {rho r w q : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 4 (movingJointProfile rho) (0,w,r,q) ∧
    ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ × ℝ => jointSeparation (movingCap rho p) (p.1,p.2.2))
      (0,w,r,q) ∧ 0 < jointSeparation (movingCap rho (0,w,r,q)) (0,r,q) ∧
    ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ × ℝ =>
      scaledGain (movingJointMixed rho (movingCap rho p) p.2.1)
        (jointSeparation (movingCap rho p)) (p.1,p.2.2)) (0,w,r,q) := by
  let p₀ : ℝ × ℝ × ℝ × ℝ := (0,w,r,q)
  let c := movingCap rho
  let lift (p : ℝ × ℝ × ℝ × ℝ) := (p.1,p.2.2)
  have hc : ContDiffAt ℝ 4 c p₀ := moving_cap_smooth_at_zero_four rho w r q
  have hc₀ : c p₀ = rho := by simp [c,movingCap,p₀]
  have hOuter (d : ℝ × ℝ) : ContDiffAt ℝ 4
      (fun p => outerScaledDiagonal (c p) d (lift p)) p₀ :=
    moving_outer_diagonal_smooth_four hrho hr d
  have hC : c (0,w,r,q) = rho := hc₀
  let sep (p : ℝ × ℝ × ℝ × ℝ) := jointSeparation (c p) (lift p)
  have hAnchor : ContDiffAt ℝ 4 (fun p => anchorSeparation (c p) (lift p)) p₀ := by
    unfold anchorSeparation meanDiagonal gapDiagonal D meanEntry gapEntry lift
    fun_prop (disch := norm_num [p₀,
      hC, (sub_pos.mpr hrho.2).ne'])
  have hSep : ContDiffAt ℝ 4 sep p₀ :=
    hAnchor.add ((by fun_prop : ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ × ℝ => p.1^2) p₀).mul
      ((hOuter meanDirection).sub (hOuter gapDirection)))
  have hSepPos : 0 < sep p₀ := by
    change 0 < jointSeparation (c p₀) (0,r,q)
    rw [hc₀]
    simpa [jointSeparation] using anchorSeparation_zero_pos (r := r) (q := q) hrho.2
  let mix (p : ℝ × ℝ × ℝ × ℝ) := movingJointMixed rho (c p) p.2.1 (lift p)
  have hMix : ContDiffAt ℝ 4 mix p₀ := moving_joint_mixed_smooth_four hrho hr
  let gain (p : ℝ × ℝ × ℝ × ℝ) := scaledGain (movingJointMixed rho (c p) p.2.1)
    (jointSeparation (c p)) (lift p)
  have hGain : ContDiffAt ℝ 4 gain p₀ := by
    have ht : ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ × ℝ => p.1) p₀ := contDiffAt_fst
    have h₁ : ContDiffAt ℝ 4 (fun p => sep p^2 + 4*(p.1^2*mix p)^2) p₀ := by fun_prop
    have h₂ : 0 < sep p₀^2 + 4*(p₀.1^2*mix p₀)^2 := by positivity
    have hS := h₁.sqrt h₂.ne'
    have hN := (contDiffAt_const (c := (2 : ℝ))).mul (hMix.pow 2)
    have hD := hS.add hSep
    exact hN.div hD (ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hSepPos))
  exact ⟨(moving_profile_smooth_four hrho hr).sub
    ((by fun_prop : ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ × ℝ => p.1^2) p₀).mul hGain),
    hSep,hSepPos,hGain⟩

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ProfileRegularity
