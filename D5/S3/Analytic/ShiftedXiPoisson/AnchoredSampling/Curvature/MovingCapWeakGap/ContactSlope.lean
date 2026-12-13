/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Exact negative derivative of the moving-cap contact offset at zero scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve

/-! First-order motion of the exact upper-depth contact threshold. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction MovingCapWeakGap MovingCapWeakGap.ContactProfile

open private regularizedHessian_smooth_in_cap from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

noncomputable section

private theorem movingCap_hasDerivAt (rho w : ℝ) :
    HasDerivAt (fun t => movingCap rho (t,w,0,0)) (rho*w) 0 := by
  have h := (hasDerivAt_const (0:ℝ) rho).div
    (((hasDerivAt_id (0:ℝ)).mul_const w).const_sub 1) (by simp)
  convert h using 1
  · funext t
    rfl
  · simp

private theorem anchor_gap_time {rho w r q : ℝ} (hrho : rho ∈ Ioo 0 1) :
    HasDerivAt
      (fun t => CubicDepthInfima.gapSquareCoefficient (movingCap rho (t,w,r,q))
        (1-t*q,(t*r)^2))
      (deriv (fun t => anchorScaleCoefficient (movingCap rho (t,w,r,q)) (1-t*q)) 0) 0 := by
  let F (p : ℝ × ℝ × ℝ) := CubicDepthInfima.gapSquareCoefficient p.1 p.2
  let m (t : ℝ) := 1-t*q
  let c (t : ℝ) := movingCap rho (t,w,r,q)
  have hm : HasDerivAt m (-q) 0 := by
    simpa [m] using ((hasDerivAt_id (0:ℝ)).mul_const q).const_sub 1
  have hc : HasDerivAt c (rho*w) 0 := movingCap_hasDerivAt _ _
  have hg : HasDerivAt (fun t : ℝ => (t*r)^2) 0 0 := by
    convert ((hasDerivAt_id (0:ℝ)).mul_const r).pow 2 using 1
    · rfl
    · simp
  have hP := hc.prodMk (hm.prodMk hg)
  have hQ := hc.prodMk (hm.prodMk (hasDerivAt_const 0 (0:ℝ)))
  have hF : DifferentiableAt ℝ F (rho,1,0) := by
    unfold F CubicDepthInfima.gapSquareCoefficient
    dsimp only
    fun_prop (disch := norm_num [(sub_pos.mpr hrho.2).ne'])
  have hC₀ : c 0 = rho := by simp [c,movingCap]
  have hM₀ : m 0 = 1 := by simp [m]
  have hP' := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP (by simp [hC₀,hM₀])
  have hQ' := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hQ (by simp [hC₀,hM₀])
  have hEq : F ∘ (fun t => (c t,m t,0)) =ᶠ[𝓝 0] fun t => anchorScaleCoefficient (c t) (m t) := by
    have hM := hm.continuousAt.tendsto.eventually (show Ioi (0:ℝ) ∈ 𝓝 (m 0) by
      rw [hM₀]
      exact Ioi_mem_nhds zero_lt_one)
    have hX := (hc.continuousAt.mul hm.continuousAt).tendsto.eventually
      (show Iio (1:ℝ) ∈ 𝓝 (c 0*m 0) by
        rw [hC₀,hM₀,mul_one]
        exact Iio_mem_nhds hrho.2)
    filter_upwards [hM,hX] with t ht ht'
    change CubicDepthInfima.gapSquareCoefficient (c t) (m t,0) = _
    rw [← zero_pow (by decide : (2 : ℕ) ≠ 0),CubicDepthInfima.gap_square_coefficient_eq]
    exact gap_coefficient_at_zero ht ht'
  rw [(hQ'.congr_of_eventuallyEq hEq.symm).deriv]
  exact hP'

private theorem outer_residue_moving_time {rho w r q : ℝ} (hrho : rho ∈ Ioo 0 1) :
    HasDerivAt
      (fun t => regularizedHessian (outerResidue (movingCap rho (t,w,r,q)))
        (depths (t,r,q)) gapDirection)
      (deriv (fun t => leadingGap (movingCap rho (t,w,r,q)) (1-t*q)) 0) 0 := by
  let c (t : ℝ) := movingCap rho (t,w,r,q)
  let m (t : ℝ) := 1-t*q
  let g (t : ℝ) := t*r
  let x (t : ℝ) := depths (t,r,q)
  let d := gapDirection
  let R (p : ℝ × (ℝ × ℝ)) := outerResidue p.1 p.2
  let p₀ : ℝ × (ℝ × ℝ) := (rho,(1,1))
  have hc : HasDerivAt c (rho*w) 0 := movingCap_hasDerivAt _ _
  have hm : HasDerivAt m (-q) 0 := by
    simpa [m] using ((hasDerivAt_id (0:ℝ)).mul_const q).const_sub 1
  have hg : HasDerivAt g r 0 := by simpa [g] using (hasDerivAt_id (0:ℝ)).mul_const r
  have hX : HasDerivAt x (-q-r,-q+r) 0 := by
    exact (hm.sub hg).prodMk (hm.add hg)
  have hP := hc.prodMk hX
  have hQ := hc.prodMk (hm.prodMk hm)
  have hc₀ : c 0 = rho := by simp [c,movingCap]
  have hx₀ : x 0 = (1,1) := by simp [x,depths]
  have hm₀ : m 0 = 1 := by simp [m]
  have hg₀ : g 0 = 0 := by simp [g]
  have hR : ContDiffAt ℝ 5 R p₀ := by
    unfold R outerResidue
    have h₂ : 2-rho ≠ 0 := ne_of_gt (by linarith only [hrho.2])
    have h₃ : 2-rho-rho ≠ 0 := ne_of_gt (by linarith only [hrho.2])
    fun_prop (disch := norm_num [p₀,h₂,h₃])
  have hR' := (hR.differentiableAt (by norm_num)).hasFDerivAt
  have hDiffP := hR'.comp_hasDerivAt_of_eq 0 hP (by simp [p₀,hc₀,hx₀])
  have hDiffQ := hR'.comp_hasDerivAt_of_eq 0 hQ (by simp [p₀,hc₀,hm₀])
  have hHalf : halfGap d = Real.sqrt 2 / 2 := by simp [d, gapDirection, halfGap]
  have hSq : (halfGap d)^2 = 1/2 := by
    rw [hHalf]
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hGap (t : ℝ) : halfGap (x t) = g t := by unfold halfGap x depths g; ring
  have hShift : ((rho*w,(-q-r,-q+r)) : ℝ × (ℝ × ℝ)) =
      (rho*w,(-q,-q)) + ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) ((2*r*halfGap d) • d) := by
    rw [hHalf]
    apply Prod.ext
    · simp
    · apply Prod.ext <;> dsimp [d,gapDirection] <;>
        nlinarith only [congrArg (fun y : ℝ => r*y)
          (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]
  let F (p : ℝ × (ℝ × ℝ)) := fderiv ℝ (outerResidue p.1) p.2 d
  let S (p : ℝ × (ℝ × ℝ)) :=
    iteratedFDeriv ℝ 2 (outerResidue p.1) p.2 (fun _ => d)
  have hF : ContDiffAt ℝ 1 F p₀ := by
    let lift (v : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) := (v.1.1,v.2)
    have hLift : ContDiffAt ℝ 5 lift (p₀,p₀.2) := by unfold lift; fun_prop
    have hComp : ContDiffAt ℝ 5 (R ∘ lift) (p₀,p₀.2) := hR.comp (p₀,p₀.2) hLift
    exact (hComp.fderiv (m := 1) contDiffAt_snd (by norm_num)).clm_apply contDiffAt_const
  have hS : ContDiffAt ℝ 1 S p₀ := by
    let lift (v : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) := (v.1.1,v.2)
    have hLift : ContDiffAt ℝ 5 lift (p₀,p₀.2) := by unfold lift; fun_prop
    have hComp : ContDiffAt ℝ 5 (R ∘ lift) (p₀,p₀.2) := hR.comp (p₀,p₀.2) hLift
    have hFp : ContDiffAt ℝ 4 F p₀ :=
      (hComp.fderiv contDiffAt_snd (by norm_num)).clm_apply contDiffAt_const
    have hF' : ContDiffAt ℝ 4 (Function.uncurry
        (fun (p : ℝ × (ℝ × ℝ)) z => F (p.1,z))) (p₀,p₀.2) :=
      hFp.comp (p₀,p₀.2) (hLift.of_le (by norm_num))
    have hD2 : ContDiffAt ℝ 1
        (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (fun z => F (p.1,z)) p.2 d) p₀ :=
      (hF'.fderiv contDiffAt_snd (by norm_num)).clm_apply contDiffAt_const
    apply hD2.congr_of_eventuallyEq
    filter_upwards [hR.eventually (by norm_num)] with p hp
    have hL : ContDiffAt ℝ 5 (fun z : ℝ × ℝ => (p.1,z)) p.2 := by fun_prop
    have hLocal : ContDiffAt ℝ 5 (outerResidue p.1) p.2 :=
      (show ContDiffAt ℝ 5 (R ∘ fun z : ℝ × ℝ => (p.1,z)) p.2 from
        (show ContDiffAt ℝ 5 R (p.1,p.2) from hp).comp p.2 hL)
    have hDiff := hLocal.fderiv_right (m := 4) (by norm_num)
    have hD := hDiff.differentiableAt (by norm_num)
    have hd := hD.hasFDerivAt.clm_apply (hasFDerivAt_const d p.2)
    unfold S
    rw [iteratedFDeriv_two_apply]
    change _ = fderiv ℝ (fun z => fderiv ℝ (outerResidue p.1) z d) p.2 d
    rw [hd.fderiv]
    try simp
  have hCX : (c 0,x 0) = p₀ := by simp [p₀,hc₀,hx₀]
  have hf := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hP hCX.symm
  have hs := (hS.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hP hCX.symm
  have hFirst := ((hg.pow 2).div_const 2).mul hs
  have hSecond := (hg.mul_const (halfGap d)).mul hf
  have hThird := hDiffP.const_mul ((halfGap d)^2)
  have hRead := hFirst.sub hSecond |>.add hThird
  have hD : fderiv ℝ R p₀ (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) d) = F p₀ := by
    let j (v : ℝ × ℝ) := (rho,v)
    have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (1,1) :=
      (hasFDerivAt_const (𝕜 := ℝ) rho (1,1)).prodMk (hasFDerivAt_id (1,1))
    have hDer := (hR'.comp (1,1) hj).fderiv
    exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L d) hDer).symm
  have hEq : (fun t => R (c t,(m t,m t))/2) =ᶠ[𝓝 0] fun t => leadingGap (c t) (m t) := by
    have hM := hm.continuousAt.tendsto.eventually (show Ioi (0:ℝ) ∈ 𝓝 (m 0) by
      rw [hm₀]
      exact Ioi_mem_nhds zero_lt_one)
    have hX := (hc.continuousAt.mul hm.continuousAt).tendsto.eventually
      (show Iio (1:ℝ) ∈ 𝓝 (c 0*m 0) by
        rw [hc₀,hm₀,mul_one]
        exact Iio_mem_nhds hrho.2)
    filter_upwards [hM,hX] with t ht ht'
    exact (residues_at_collision ht ht').2
  have hb := (hDiffQ.div_const 2).congr_of_eventuallyEq hEq.symm
  rw [hb.deriv]
  convert hRead using 1
  · funext t
    unfold regularizedHessian
    rw [hGap]
    rfl
  · change (fderiv ℝ R p₀) (rho*w,(-q,-q)) / 2 = _
    have hFg : (F ∘ fun t => (c t,x t)) 0 = F p₀ := by simp only [Function.comp_apply,hCX]
    have hG0 : (g^2) 0 = 0 := by simp [hg₀]
    simp only [hG0,hg₀,hFg,hSq,zero_mul,add_zero,zero_div]
    rw [hShift]
    simp only [map_add,map_smul,smul_eq_mul,hD]
    ring

private theorem moving_collision_coefficient_derivatives {rho w r q : ℝ} (hrho : rho ∈ Ioo 0 1) :
    let A (z : ℝ) := anchorScaleCoefficient z 1
    let b (z : ℝ) := leadingGap z 1
    let c (t : ℝ) := movingCap rho (t,w,r,q)
    let m (t : ℝ) := 1-t*q
    HasDerivAt (fun t => anchorScaleCoefficient (c t) (m t))
      (rho * (w-q) * deriv A rho + 7*q*A rho) 0 ∧
    HasDerivAt (fun t => leadingGap (c t) (m t))
      (rho * (w-q) * deriv b rho + 2*q*b rho) 0 := by
  intro A b c m
  have hc : HasDerivAt c (rho*w) 0 := movingCap_hasDerivAt _ _
  have hm : HasDerivAt m (-q) 0 := by
    simpa [m] using ((hasDerivAt_id (0:ℝ)).mul_const q).const_sub 1
  have hc₀ : c 0 = rho := by simp [c,movingCap]
  have hm₀ : m 0 = 1 := by simp [m]
  have hCM : (c*m) 0 = rho := by simp [hc₀,hm₀]
  have hP : HasDerivAt (c*m) (rho*(w-q)) 0 := by
    convert hc.mul hm using 1
    simp [hc₀,hm₀]
    ring
  have hA : DifferentiableAt ℝ A rho := by
    unfold A anchorScaleCoefficient
    fun_prop (disch := norm_num [(sub_pos.mpr hrho.2).ne'])
  have hb : DifferentiableAt ℝ b rho := by
    have h₂ : 2-rho ≠ 0 := by linarith only [hrho.2]
    unfold b leadingGap
    fun_prop (disch := norm_num [(sub_pos.mpr hrho.2).ne',h₂])
  have hAD := hA.hasDerivAt.comp_of_eq 0 hP hCM.symm
  have hbD := hb.hasDerivAt.comp_of_eq 0 hP hCM.symm
  have denom (n : ℕ) : (m^n) 0 ≠ 0 := by simp [hm₀]
  have h₁ := hAD.div (hm.pow 7) (denom 7)
  have h₂ := hbD.div (hm.pow 2) (denom 2)
  constructor
  · convert h₁ using 1
    · funext t
      unfold A anchorScaleCoefficient
      simp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, mul_one, one_pow, mul_assoc]
      rw [div_div]
    · simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, hc₀, hm₀, mul_one, one_pow]
      ring
  · convert h₂ using 1
    · funext t
      unfold b leadingGap
      simp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, mul_one, one_pow, mul_assoc]
      rw [div_div]
      ring
    · simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, hc₀, hm₀, mul_one, one_pow]
      ring

open private movingNormalized movingJointMixed movingScaledMixed reducedMovingProfile from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
open private outerScaledMixed outerScaledDiagonal from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

private theorem moving_profile_time_derivative {rho w r q : ℝ} (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    let A (z : ℝ) := anchorScaleCoefficient z 1
    let b (z : ℝ) := leadingGap z 1
    let c (t : ℝ) := movingCap rho (t,w,r,q)
    let m (t : ℝ) := 1-t*q
    HasDerivAt (fun t => movingJointProfile rho (t,w,r,q))
      (r^2*(rho*(w-q)*deriv A rho+7*q*A rho) +
        (q-w)^2*deriv (fun t => radialCoefficient (c t) rho (m t)) 0 +
        (rho*(w-q)*deriv b rho+2*q*b rho)/r^3) 0 := by
  intro A b c m
  have hc : HasDerivAt c (rho*w) 0 := movingCap_hasDerivAt _ _
  have hm : HasDerivAt m (-q) 0 := by simpa [m] using ((hasDerivAt_id (0:ℝ)).mul_const q).const_sub 1
  have hc0 : c 0 = rho := by simp [c,movingCap]
  have hm0 : m 0 = 1 := by simp [m]
  have hR : DifferentiableAt ℝ (fun t => radialCoefficient (c t) rho (m t)) 0 := by
    have hc' := hc.differentiableAt
    have hm' := hm.differentiableAt
    unfold radialCoefficient U
    dsimp only
    fun_prop (disch := simp [hc0,hm0,hrho.1.ne',(sub_pos.mpr hrho.2).ne'])
  have hA := (moving_collision_coefficient_derivatives (w := w) (r := r) (q := q) hrho).1
  have hb := (moving_collision_coefficient_derivatives (w := w) (r := r) (q := q) hrho).2
  have ha := anchor_gap_time (w := w) (r := r) (q := q) hrho
  have hh := outer_residue_moving_time (w := w) (r := r) (q := q) hrho
  rw [hA.deriv] at ha
  rw [hb.deriv] at hh
  let d (t : ℝ) := jointSeparation (c t) (t,r,q)
  let mix (t : ℝ) := movingJointMixed rho (c t) w (t,r,q)
  let p₀ : ℝ × ℝ × ℝ × ℝ := (0,w,r,q)
  have hPath : ContDiffAt ℝ 3 (fun t : ℝ => (t,w,r,q)) 0 := by fun_prop
  obtain ⟨_,hSep,hPos,_⟩ := moving_joint_profile_extension hrho hr (w := w) (q := q)
  have hDC : ContDiffAt ℝ 3 d 0 := by
    change ContDiffAt ℝ 3 ((fun p : ℝ × ℝ × ℝ × ℝ =>
      jointSeparation (movingCap rho p) (p.1,p.2.2)) ∘ (fun t : ℝ => (t,w,r,q))) 0
    exact hSep.comp 0 hPath
  have hDPos : 0 < d 0 := hPos
  have hG (e : ℝ × ℝ) : ContDiffAt ℝ 3
      (fun t => outerScaledDiagonal (c t) e (t,r,q)) 0 := by
    let R (p : ℝ × (ℝ × ℝ)) := regularizedHessian (outerResidue p.1) p.2 e
    let x (t : ℝ) := depths (t,r,q)
    have hC : ContDiffAt ℝ 3 (fun t => (c t,x t)) 0 := by
      unfold c movingCap x depths
      fun_prop (disch := norm_num)
    have hx0 : x 0 = (1,1) := by simp [x,depths]
    have hR : ContDiffAt ℝ 3 R (c 0,x 0) := by
      rw [hc0,hx0]
      exact regularizedHessian_smooth_in_cap hrho e
    unfold outerScaledDiagonal
    exact ((show ContDiffAt ℝ 3 (R ∘ fun t => (c t,x t)) 0 from hR.comp 0 hC).div_const (r^3))
  have hAnchorMix : ContDiffAt ℝ 3 (fun t => movingScaledMixed rho (c t) t w r q) 0 := by
    have hC : ContDiffAt ℝ 3 c 0 := by unfold c movingCap; fun_prop (disch := norm_num)
    unfold movingScaledMixed
    fun_prop (disch := norm_num [hc0,(sub_pos.mpr hrho.2).ne'])
  have hOuterMixEq : (fun t => outerScaledMixed (c t) (t,r,q)) =
      fun t => (outerScaledDiagonal (c t) (0,1) (t,r,q) -
        outerScaledDiagonal (c t) (1,0) (t,r,q))/2 := by
    funext t
    unfold outerScaledMixed outerScaledDiagonal
    ring
  have hOuterMix : ContDiffAt ℝ 3 (fun t => outerScaledMixed (c t) (t,r,q)) 0 := by
    rw [hOuterMixEq]
    exact ((hG (0,1)).sub (hG (1,0))).div_const 2
  have hMixed : ContDiffAt ℝ 3 mix 0 := hAnchorMix.add hOuterMix
  let gain (t : ℝ) := scaledGain (movingJointMixed rho (c t) w) (jointSeparation (c t)) (t,r,q)
  have hSquare : ContDiffAt ℝ 3 (fun t : ℝ => t^2) 0 := by fun_prop
  have hRad : ContDiffAt ℝ 3 (fun t => d t^2+4*(t^2*mix t)^2) 0 := by fun_prop
  have hRadPos : 0 < d 0^2+4*(0^2*mix 0)^2 := by positivity
  have hGain : ContDiffAt ℝ 3 gain 0 := by
    have he := ((contDiffAt_const (c := (2:ℝ))).mul (hMixed.pow 2)).div
      ((hRad.sqrt hRadPos.ne').add hDC)
      (ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hDPos))
    exact he
  have hT₂ : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    convert (hasDerivAt_id (𝕜 := ℝ) 0).pow 2 using 1 <;> first | rfl | norm_num
  have hG₂ : HasDerivAt (fun t : ℝ => t^2*gain t) 0 0 := by
    convert hT₂.mul (hGain.differentiableAt (by norm_num)).hasDerivAt using 1
    try simp
  convert (((ha.const_mul (r^2)).add (hR.hasDerivAt.const_mul ((q-w)^2))).add
    (hh.div_const (r^3))).sub hG₂ using 1
  · funext t
    rfl
  · rw [sub_zero]

set_option maxHeartbeats 800000 in
private theorem swap_time_and_depth_derivatives {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × E → ℝ}
    {x : E} (v : E) (hF : ContDiffAt ℝ 2 F (0,x)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun y : E => F (t,y)) x v)
      (fderiv ℝ (fun y : E => deriv (fun t : ℝ => F (t,y)) 0) x v) 0 := by
  let p : ℝ × E := (0,x)
  let R := fderiv ℝ (fderiv ℝ F) p
  have hD : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hSym : R (1,0) (0,v) = R (0,v) (1,0) :=
    hF.isSymmSndFDerivAt (by simp) _ _
  have hOpen := (hF.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hLine : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
  have hSlice (t : ℝ) : HasFDerivAt (fun y : E => (t,y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  have hV := (hD.hasFDerivAt.comp_hasDerivAt 0 hLine).clm_apply (hasDerivAt_const 0 (0,v))
  have hvEq : (fun t : ℝ => fderiv ℝ (fun y : E => F (t,y)) x v) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ F (t,x) (0,v)) := by
    filter_upwards [hLine.continuousAt.tendsto.eventually hOpen] with t ht
    exact congrArg (fun A : E →L[ℝ] ℝ => A v)
      ((ht.hasFDerivAt.comp x (hSlice t)).fderiv)
  have hLift : HasFDerivAt (fun y : E => ((0:ℝ),y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hSlice 0
  have hL := (hD.hasFDerivAt.comp x hLift).clm_apply (hasFDerivAt_const ((1:ℝ),(0:E)) x)
  have hlEq : (fun y : E => deriv (fun t : ℝ => F (t,y)) 0) =ᶠ[𝓝 x]
      (fun y : E => fderiv ℝ F (0,y) (1,0)) := by
    filter_upwards [hLift.continuousAt.tendsto.eventually hOpen] with y hy
    have ht : HasDerivAt (fun t : ℝ => (t,y)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)
    exact (hy.hasFDerivAt.comp_hasDerivAt 0 ht).deriv
  have hEq := congrArg (fun L : E →L[ℝ] ℝ => L v) (hL.congr_of_eventuallyEq hlEq).fderiv
  have hEq' : fderiv ℝ (fun y : E => deriv (fun t : ℝ => F (t,y)) 0) x v = R (0,v) (1,0) := by
    simpa [R] using hEq
  rw [hEq', ← hSym]
  simpa [R] using hV.congr_of_eventuallyEq hvEq

open private movingGradient moving_stationary_branch moving_contact_curve moving_gradient_smooth
  leadingProfile leading_gradient leading_gradient_derivative depthGradient diagonalMap
  capAt capAt_admissible moving_sublevels_localize scaledDepth scaledDepth_inverse scaledDepth_feasible
  depthTriangle_of_scaled depthGradient_eq_zero_iff moving_hessian_eventually_positive
  strictConvexOn_of_pos_second cap_contact_of_has_unique_stationary hessian_bddBelow from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve

open private moving_joint_profile_zero reduced_moving_exact movingJointDirection from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

private theorem moving_slope_from_gradient {rho k : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hk : 0 < k) (hA : 0 < anchorScaleCoefficient rho 1) (hD : 0 < radialCoefficient rho rho 1)
    (hScale : 2*anchorScaleCoefficient rho 1*k^5 = 3*leadingGap rho 1)
    {M : ℝ × ℝ}
    (hTime : HasDerivAt (fun t : ℝ => movingGradient rho ((t,k),(k,k))) M 0) :
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      HasDerivAt W (-M.1/(10*anchorScaleCoefficient rho 1)+M.2/(2*radialCoefficient rho rho 1)) 0 ∧
      ∃ s : ℝ × ℝ → ℝ × ℝ, s (0,k) = (k,k) ∧ ContDiffAt ℝ 2 s (0,k) ∧
        (∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,s p) = 0) ∧
        (∀ᶠ v in 𝓝 ((0,k),(k,k)), movingGradient rho v = 0 ↔ s v.1 = v.2) ∧
        (∀ᶠ p in 𝓝 (0,k), (s p).1 < (s p).2 ↔ W p.1 < p.2) := by
  let G := movingGradient rho
  let u : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let b := leadingGap rho 1
  let L := fderiv ℝ G u
  have hG := moving_gradient_smooth (w := k) (q := k) hrho hk.ne'
  have hAt (w : ℝ) : (fun x : ℝ × ℝ => G ((0,w),x)) = depthGradient (leadingProfile A b D w) := by
    have hF : (fun x : ℝ × ℝ => movingJointProfile rho (0,w,x)) = leadingProfile A b D w := by
      funext x
      rw [moving_joint_profile_zero hrho]
      unfold A b D leadingProfile
      ring
    funext x
    unfold G movingGradient
    rw [hF]
  have hT : L ((1,0),(0,0)) = M := by
    have hPath : HasDerivAt (fun t : ℝ => ((t,k),(k,k))) ((1,0),(0,0)) 0 :=
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 k)).prodMk (hasDerivAt_const 0 (k,k))
    have hG' : HasFDerivAt G L u := (hG.differentiableAt (by norm_num)).hasFDerivAt
    exact (hG'.comp_hasDerivAt_of_eq 0 hPath rfl).unique hTime
  have hWpartial : L ((0,1),(0,0)) = (0,-2*D) := by
    have hPath : HasDerivAt (fun w : ℝ => (((0 : ℝ),w),(k,k))) ((0,1),(0,0)) k :=
      ((hasDerivAt_const k (0:ℝ)).prodMk (hasDerivAt_id k)).prodMk (hasDerivAt_const k (k,k))
    have hG' : HasFDerivAt G L u := (hG.differentiableAt (by norm_num)).hasFDerivAt
    apply (hG'.comp_hasDerivAt_of_eq k hPath rfl).unique
    have hEq (w : ℝ) : G ((0,w),(k,k)) = (2*A*k-3*b/k^4,2*D*(k-w)) := by
      change (fun x : ℝ × ℝ => G ((0,w),x)) (k,k) = _
      rw [hAt]
      exact leading_gradient A b D w hk.ne'
    have h := (hasDerivAt_const k (2*A*k-3*b/k^4)).prodMk
      (((hasDerivAt_id k).const_sub k).const_mul (2*D))
    simpa only [Function.comp_def, hEq, id_eq, mul_neg, mul_one, neg_mul] using h
  have hDepth (x : ℝ × ℝ) : L ((0,0),x) = diagonalMap (10*A) (2*D) x := by
    have hInc : HasFDerivAt (fun x : ℝ × ℝ => ((0,k),x))
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) (k,k) :=
      (hasFDerivAt_const (𝕜 := ℝ) ((0:ℝ),k) (k,k)).prodMk (hasFDerivAt_id (k,k))
    have hG' : HasFDerivAt G L u := (hG.differentiableAt (by norm_num)).hasFDerivAt
    have hCompare := leading_gradient_derivative (D := D) (w := k) hk hScale
    rw [← hAt] at hCompare
    have hEq := (hG'.comp (k,k) hInc).unique hCompare
    exact congrArg (fun f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => f x) hEq
  obtain ⟨s, hs0, hs, hStat, hUnique, hZero⟩ := moving_stationary_branch hrho hk hA hD hScale
  obtain ⟨W,hW₀,hW,hContact,_,hSign⟩ := moving_contact_curve hs hZero
  let P (t : ℝ) := (t,W t)
  let R (t : ℝ) := (s (P t)).1
  have hP0 : P 0 = (0,k) := by simp [P,hW₀]
  have hPC : ContDiffAt ℝ 1 P 0 :=
    (contDiffAt_id.prodMk (hW.of_le (by norm_num)))
  have hRC : ContDiffAt ℝ 1 R 0 :=
    ((hP0.symm ▸ hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp 0 hPC).fst
  have hR0 : R 0 = k := by simp [R,hP0,hs0]
  let w' := deriv W 0
  let r' := deriv R 0
  have hW' : HasDerivAt W w' 0 := (hW.differentiableAt (by norm_num)).hasDerivAt
  have hR' : HasDerivAt R r' 0 := (hRC.differentiableAt (by norm_num)).hasDerivAt
  let J (t : ℝ) := (P t,(R t,R t))
  have hJ : HasDerivAt J ((1,w'),(r',r')) 0 :=
    ((hasDerivAt_id 0).prodMk hW').prodMk (hR'.prodMk hR')
  have hJ0 : J 0 = u := by simp [J,u,hR0,hP0]
  have hPath := (hP0 ▸ hPC.continuousAt.tendsto).eventually hStat
  have hEq : G ∘ J =ᶠ[𝓝 0] (fun _ => (0,0)) := by
    filter_upwards [hPath,hContact] with t ht h
    have he : s (P t) = (R t,R t) := Prod.ext rfl h
    change G (P t,(R t,R t)) = 0
    rwa [← he]
  have hG' : HasFDerivAt G L u := (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hLin : L ((1,w'),(r',r')) = 0 :=
    ((hJ0.symm ▸ hG').comp_hasDerivAt 0 hJ).unique
      ((hasDerivAt_const 0 ((0:ℝ),0)).congr_of_eventuallyEq hEq)
  have hVec : (((1:ℝ),w'),(r',r')) =
      ((1,0),(0,0)) + w' • (((0:ℝ),1),(0,0)) + ((0,0),(r',r')) := by
    ext <;> simp
  rw [hVec,map_add,map_add,map_smul,hT,hWpartial,hDepth] at hLin
  have hFirst : M.1 + 10*A*r' = 0 := by
    have h := congrArg Prod.fst hLin
    simp [diagonalMap] at h
    linarith only [h]
  have hSecond : M.2 - 2*D*w' + 2*D*r' = 0 := by
    have h := congrArg Prod.snd hLin
    simp [diagonalMap] at h
    linarith only [h]
  have hrEq : r' = -M.1/(10*A) := by
    apply (eq_div_iff (by positivity : 10*A ≠ 0)).2
    linarith only [hFirst]
  have hwEq : w' = r'+M.2/(2*D) := by
    have h : w'-r' = M.2/(2*D) := by
      apply (eq_div_iff (by positivity : 2*D ≠ 0)).2
      linarith only [hSecond]
    linarith only [h]
  rw [hrEq] at hwEq
  exact ⟨W,hW₀,hW,hwEq ▸ hW',s,hs0,hs,hStat,hUnique,hSign⟩

set_option maxHeartbeats 600000 in
private theorem moving_gradient_time_derivative {rho k : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hk : 0 < k) (hScale : 2*anchorScaleCoefficient rho 1*k^5 = 3*leadingGap rho 1) :
    let A (z : ℝ) := anchorScaleCoefficient z 1
    let b (z : ℝ) := leadingGap z 1
    let M := (10*A rho*k^2,
      k^2*(7*A rho-rho*deriv A rho)+(2*b rho-rho*deriv b rho)/k^3)
    HasDerivAt (fun t : ℝ => movingGradient rho ((t,k),(k,k))) M 0 := by
  intro A b M
  let F (v : ℝ × (ℝ × ℝ)) := movingJointProfile rho (v.1,k,v.2)
  let Z : ℝ × ℝ := (k,k)
  have hC := (moving_joint_profile_extension (w := k) (q := k) hrho hk.ne').1
  have hLift : ContDiffAt ℝ 2 (fun v : ℝ × (ℝ × ℝ) => (v.1,k,v.2)) (0,Z) := by fun_prop
  have hF : ContDiffAt ℝ 2 F (0,Z) :=
    (show ContDiffAt ℝ 2 (movingJointProfile rho ∘ fun v : ℝ × (ℝ × ℝ) => (v.1,k,v.2))
      (0,Z) from (hC.of_le (by norm_num)).comp (0,Z) hLift)
  let R (p : ℝ × ℝ) := radialCoefficient p.1 rho p.2
  have hR : DifferentiableAt ℝ R (rho,1) := by
    unfold R radialCoefficient U
    dsimp only
    fun_prop (disch := norm_num [hrho.1.ne',(sub_pos.mpr hrho.2).ne'])
  let T (q : ℝ) := fderiv ℝ R (rho,1) (rho*k,-q)
  have hRder (r q : ℝ) :
      deriv (fun t => radialCoefficient (movingCap rho (t,k,r,q)) rho (1-t*q)) 0 = T q := by
    have hc : HasDerivAt (fun t => movingCap rho (t,k,r,q)) (rho*k) 0 := movingCap_hasDerivAt _ _
    have hm : HasDerivAt (fun t : ℝ => 1-t*q) (-q) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const q).const_sub 1
    exact (hR.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hc.prodMk hm) (by simp [movingCap])).deriv
  let a (q : ℝ) := rho*(k-q)*deriv A rho+7*q*A rho
  let e (q : ℝ) := rho*(k-q)*deriv b rho+2*q*b rho
  let P (x : ℝ × ℝ) := x.1^2*a x.2+(x.2-k)^2*T x.2+e x.2/x.1^3
  have hEv : (fun x : ℝ × ℝ => deriv (fun t => F (t,x)) 0) =ᶠ[𝓝 Z] P := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (Ioi_mem_nhds (show 0 < Z.1 from hk))] with x hx
    exact ((moving_profile_time_derivative (w := k) (q := x.2) hrho
      (show (0:ℝ)<x.1 from hx).ne').deriv).trans (by
      dsimp only [P,a,e]
      rw [hRder])
  have hPC : DifferentiableAt ℝ P Z := by
    unfold P a e T
    fun_prop (disch := exact pow_ne_zero _ hk.ne')
  have hPartial₁ : fderiv ℝ P Z (1,0) = M.1 := by
    let line (r : ℝ) := (r,k)
    have hl : HasDerivAt line (1,0) k := (hasDerivAt_id k).prodMk (hasDerivAt_const k k)
    have h := hPC.hasFDerivAt.comp_hasDerivAt (f := line) k hl
    have hEval : P ∘ line = fun r => r^2*(7*k*A rho)+(2*k*b rho)/(r^3) := by
      funext r
      simp [P,line,a,e]
    rw [hEval] at h
    have hR := (((hasDerivAt_id k).pow 2).mul_const (7*k*A rho)).add
      ((hasDerivAt_const k (2*k*b rho)).div ((hasDerivAt_id k).pow 3) (pow_ne_zero _ hk.ne'))
    have hR' : HasDerivAt (fun r => r^2*(7*k*A rho)+(2*k*b rho)/(r^3))
        (14*k^2*A rho-6*b rho/k^3) k := by
      convert hR using 1
      · rfl
      · simp only [id_eq, Pi.pow_apply]
        field_simp [hk.ne']
        ring
    rw [h.unique hR']
    change 14*k^2*A rho-6*b rho/k^3 = 10*A rho*k^2
    field_simp [hk.ne']
    dsimp [A,b] at *
    linear_combination 2*hScale
  have hPartial₂ : fderiv ℝ P Z (0,1) = M.2 := by
    let line (q : ℝ) := (k,q)
    have hl : HasDerivAt line (0,1) k := (hasDerivAt_const k k).prodMk (hasDerivAt_id k)
    have h := hPC.hasFDerivAt.comp_hasDerivAt (f := line) k hl
    have hTd : DifferentiableAt ℝ T k := by unfold T; fun_prop
    have hD : HasDerivAt (fun q : ℝ => (q-k)^2*T q) 0 k := by
      have hs := (((hasDerivAt_id k).sub_const k).pow 2).mul hTd.hasDerivAt
      convert hs using 1
      · rfl
      · simp
    have ha : HasDerivAt a (7*A rho-rho*deriv A rho) k := by
      have hh := (((hasDerivAt_id k).const_sub k).const_mul rho).mul_const (deriv A rho)
      have hh' := ((hasDerivAt_id k).const_mul 7).mul_const (A rho)
      convert hh.add hh' using 1
      · funext x
        dsimp [a,e]
      · simp
        ring
    have he : HasDerivAt e (2*b rho-rho*deriv b rho) k := by
      have hh := (((hasDerivAt_id k).const_sub k).const_mul rho).mul_const (deriv b rho)
      have hh' := ((hasDerivAt_id k).const_mul 2).mul_const (b rho)
      convert hh.add hh' using 1
      · funext x
        dsimp [a,e]
      · simp
        ring
    have hy : HasDerivAt (P ∘ line) M.2 k := by
      convert ((ha.const_mul (k^2)).add hD).add (he.div_const (k^3)) using 1
      · rfl
      · simp [M]
    exact h.unique hy
  have hEq := hEv.fderiv_eq (𝕜 := ℝ)
  have h₁ := swap_time_and_depth_derivatives ((1,0) : ℝ × ℝ) hF
  have h₂ := swap_time_and_depth_derivatives ((0,1) : ℝ × ℝ) hF
  rw [hEq,hPartial₁] at h₁
  rw [hEq,hPartial₂] at h₂
  have hM : (M.1,M.2) = M := Prod.eta _
  exact hM ▸ h₁.prodMk h₂

private theorem contact_slope_polynomial_positive {rho : ℝ}
    (hr : rho ∈ Icc (4/5 : ℝ) (5/6)) :
    0 < -14400 + 45120*rho - 63264*rho^2 + 55080*rho^3 -
      28764*rho^4 + 9132*rho^5 - 1536*rho^6 := by
  let x := rho-4/5
  have h0 : 0 ≤ x := sub_nonneg.mpr hr.1
  have h1 : x ≤ 1/30 := by dsimp [x]; linarith only [hr.2]
  have hpow (n : ℕ) : x^n ≤ (1/30 : ℝ)^n := pow_le_pow_left₀ h0 h1 n
  have he :
      -14400 + 45120*rho - 63264*rho^2 + 55080*rho^3 - 28764*rho^4 +
        9132*rho^5 - 1536*rho^6 =
      3374784/15625 + (20078016/3125)*x - (525888/125)*x^2 +
        (143784/25)*x^3 - (34908/5)*x^4 + (8796/5)*x^5 - 1536*x^6 := by
    unfold x
    ring
  rw [he]
  nlinarith only [h0, pow_nonneg h0 3, pow_nonneg h0 5, hpow 2, hpow 4, hpow 6]

private theorem contact_slope_candidate_negative {rho k : ℝ}
    (hr : rho ∈ Icc (4/5 : ℝ) (5/6)) (hk : 0 < k) :
    let P := 30*rho^2-33*rho+36
    let R := rho^2-2*rho+4
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let A := P/(1-rho)
    let Amean := rho*(60*rho-33)/(1-rho) + rho*P/(1-rho)^2 - 7*A
    let blog := rho*(2*rho-2)/R + rho/(2-rho) + rho/(1-rho) - 2
    (-k^2*(1+(Amean+(2*A/3)*blog)/(2*D)) < 0) := by
  intro P R D A Amean blog
  have hs : 0 < 1-rho := by linarith only [hr.2]
  have hu : 0 < 2-rho := by linarith only [hr.2]
  have hR : 0 < R := by dsimp [R]; nlinarith only [sq_nonneg (rho-1)]
  have hd : 0 < D := by
    exact div_pos (mul_pos (by linarith only [hr.1])
      (by nlinarith only [sq_nonneg (rho-53/72)]))
      (mul_pos (by norm_num) (pow_pos hs 2))
  let M := 6*(1-rho)^2*(2-rho)*R
  have hM : 0 < M := by dsimp [M]; positivity
  have he : M*(2*D + Amean+(2*A/3)*blog) =
      -14400 + 45120*rho - 63264*rho^2 + 55080*rho^3 - 28764*rho^4 +
        9132*rho^5 - 1536*rho^6 := by
    have hR' : rho^2-2*rho+4 ≠ 0 := hR.ne'
    dsimp [M,D,Amean,A,blog,P,R]
    have hR'' : 4-rho*2+rho^2 ≠ 0 := by
      convert hR' using 1
      ring
    field_simp [hs.ne',hu.ne',hR']
    ring_nf
    field_simp [hR'']
    ring
  have hSum : 0 < 2*D + Amean+(2*A/3)*blog :=
    pos_of_mul_pos_right (he ▸ contact_slope_polynomial_positive hr) hM.le
  have hDen : 0 < 2*D := by positivity
  have hP : 0 < 1+(Amean+(2*A/3)*blog)/(2*D) := by
    rw [← div_self hDen.ne', ← add_div]
    exact div_pos (by linarith only [hSum]) hDen
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hk 2)) hP

private theorem coefficients_cap_derivative {rho : ℝ} (hρ : rho ∈ Ioo 0 1) :
    let P := 30*rho^2-33*rho+36
    let R := rho^2-2*rho+4
    deriv (fun x => anchorScaleCoefficient x 1) rho =
      (60*rho-33)/(1-rho) + P/(1-rho)^2 ∧
    deriv (fun x => leadingGap x 1) rho =
      leadingGap rho 1*((2*rho-2)/R+1/(2-rho)+1/(1-rho)) := by
  intro P R
  have hs : 0 < 1-rho := sub_pos.mpr hρ.2
  have hu : 0 < 2-rho := by linarith only [hρ.2]
  have hR : 0 < R := by dsimp [R]; nlinarith only [sq_nonneg (rho-1)]
  have hX := hasDerivAt_id rho
  have hP := (((hX.pow 2).const_mul 30).sub (hX.const_mul 33)).add_const 36
  have hS := hX.const_sub 1
  have hQ := (((hX.pow 2).sub (hX.const_mul 2)).add_const 4)
  have hU := hX.const_sub 2
  have hD := ((hU.const_mul 4).mul hS)
  have hD₀ : (4*(2-rho))*(1-rho) ≠ 0 := by positivity
  constructor
  · have h := hP.div hS (by simpa using hs.ne')
    have h₁ : HasDerivAt (fun x => anchorScaleCoefficient x 1)
        ((60*rho-33)/(1-rho) + P/(1-rho)^2) rho := by
      convert h using 1
      · funext x
        simp [anchorScaleCoefficient]
      · dsimp [P]
        field_simp [hs.ne']
        ring
    exact h₁.deriv
  · have h := hQ.div hD (by simpa using hD₀)
    have h₂ : HasDerivAt (fun x => leadingGap x 1)
        (leadingGap rho 1*((2*rho-2)/R+1/(2-rho)+1/(1-rho))) rho := by
      convert h using 1
      · funext x
        simp [leadingGap]
      · have hr' : rho^2-2*rho+4 ≠ 0 := hR.ne'
        dsimp [R,leadingGap]
        simp only [mul_one,one_pow]
        field_simp [hs.ne',hu.ne',hr']
        ring_nf
        have hr'' : 4-rho*2+rho^2 ≠ 0 := by
          convert hr' using 1
          ring
        field_simp [hr'']
        ring
    exact h₂.deriv

open private radial_threshold_data from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.BoundaryDepthOptimization

private theorem contact_of_stationary_branch {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : 0 < k) (hA : 0 < anchorScaleCoefficient rho 1)
    (hScale : 2 * anchorScaleCoefficient rho 1 * k^5 = 3 * leadingGap rho 1)
    (hkDef : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    {s : ℝ × ℝ → ℝ × ℝ} {W : ℝ → ℝ}
    (hs0 : s (0,k) = (k,k)) (hs : ContDiffAt ℝ 2 s (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,s p) = 0)
    (hUnique : ∀ᶠ v in 𝓝 ((0,k),(k,k)), movingGradient rho v = 0 ↔ s v.1 = v.2)
    (hSign : ∀ᶠ p in 𝓝 (0,k), (s p).1 < (s p).2 ↔ W p.1 < p.2) :
    let H (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) x.1 x.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
      ∀ a ∈ cappedUnitDirections, H p a = Q p → (a.1.2 = 1 ↔ p.2 ≤ W p.1) := by
  intro H Q
  obtain ⟨hρ,hD⟩ := radial_threshold_data hRoot
  let F (p x : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,x)
  let S (p x : ℝ × ℝ) := jointSeparation (capAt rho p) (p.1,x)
  let u : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let lift (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  have hLift : ContDiffAt ℝ 3 lift u := by unfold lift; fun_prop
  obtain ⟨hBaseSmooth,hBaseSep,hBasePos,_⟩ :=
    moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
  have hSmooth : ContDiffAt ℝ 3 (fun v : (ℝ × ℝ) × (ℝ × ℝ) => F v.1 v.2) u :=
    (show ContDiffAt ℝ 3 (movingJointProfile rho ∘ lift) u from hBaseSmooth.comp u hLift)
  have hSep : ContinuousAt (fun v : (ℝ × ℝ) × (ℝ × ℝ) => S v.1 v.2) u :=
    (show ContinuousAt ((fun p : ℝ × ℝ × ℝ × ℝ => jointSeparation (movingCap rho p)
      (p.1,p.2.2)) ∘ lift) u from hBaseSep.continuousAt.comp_of_eq hLift.continuousAt rfl)
  have hSepPos : 0 < S u.1 u.2 := hBasePos
  have hR : ∀ᶠ v : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 u,
      0 < v.2.1 ∧ v.1.1 * (v.2.1 + v.2.2) < 1 := by
    have hc : ContinuousAt (fun v : (ℝ × ℝ) × (ℝ × ℝ) =>
        v.1.1 * (v.2.1 + v.2.2)) u := by fun_prop
    exact ((continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hk)).and
      (hc.eventually (Iio_mem_nhds (show u.1.1 * (u.2.1 + u.2.2) < 1 by simp [u])))
  have hHess := moving_hessian_eventually_positive hρ hk hScale hA hD
  obtain ⟨ε,hε,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    (hR.and ((hSmooth.eventually (by norm_num)).and
      ((hSep.eventually (Ioi_mem_nhds hSepPos)).and (hHess.and hUnique))))
  let C := Metric.ball ((k,k) : ℝ × ℝ) ε
  let B := {x : ℝ × ℝ | x.1 ≤ x.2}
  have hsT : Tendsto s (𝓝 (0,k)) (𝓝 (k,k)) := hs0 ▸ hs.continuousAt.tendsto
  have hSub := moving_sublevels_localize hRoot ε hε
  rw [← hkDef] at hSub
  filter_upwards [Metric.ball_mem_nhds (0,k) hε, capAt_admissible (k := k) hρ,
    hsT.eventually (Metric.ball_mem_nhds (k,k) hε), hStat, hSign, hSub] with
    p hp hCap hsIn hsStat hSgn hpSub
  intro ht a ha haOpt
  let c := capAt rho p
  let t := p.1
  let w := p.2
  let base := diagonalCurvature c (1-t*w)
  let V (x : ℝ × ℝ) := base + t^2 * F p x
  let x := scaledDepth t a.1
  have hClose : x ∈ C := hpSub ht a ha (haOpt.trans_lt (lt_add_of_pos_right _ (pow_pos ht 5)))
  have hxFeas : x ∈ B := scaledDepth_feasible ht ha.1
  have hProd : c * (1-t*w) = rho := div_mul_cancel₀ _ hCap.2.ne'
  have hProperties (y : ℝ × ℝ) (hy : y ∈ C) :
      (0 < y.1 ∧ t * (y.1+y.2) < 1) ∧
        ContDiffAt ℝ 2 (F p) y ∧ 0 < S p y ∧
        (∀ d : ℝ × ℝ, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (F p)) y d d) ∧
        (movingGradient rho (p,y) = 0 ↔ s p = y) := by
    have he := hBox (p,y) (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hp) (Metric.mem_ball.mp hy))
    refine ⟨he.1,?_,he.2.2.1,he.2.2.2.1,he.2.2.2.2⟩
    exact (he.2.1.comp y (by fun_prop : ContDiffAt ℝ 3 (fun z => (p,z)) y)).of_le (by norm_num)
  have hStrict : StrictConvexOn ℝ C (F p) :=
    strictConvexOn_of_pos_second (convex_ball _ _) (fun y hy => (hProperties y hy).2.1)
      (fun y hy => (hProperties y hy).2.2.2.1)
  have hExact (y : ℝ × ℝ) (hy : y ∈ C ∩ B) :
      ∃ d : ℝ × ℝ, (depths (t,y),d) ∈ cappedUnitDirections ∧ H p (depths (t,y),d) = V y ∧
      ∀ e : ℝ × ℝ, euclideanSquare e = 1 → V y ≤ H p (depths (t,y),e) := by
    obtain ⟨hR,_,hS,_,_⟩ := hProperties y hy.1
    have hDepth := depthTriangle_of_scaled ht hR.1 hy.2 hR.2
    obtain ⟨hUnit,hValue,hDir⟩ := reduced_moving_exact hCap.1 ht hCap.2 hρ.2 hProd hRoot
      hR.1 hDepth hS
    exact ⟨_,⟨hDepth,hUnit⟩,hValue,fun e he => (hDir e he).1⟩
  have hMin : IsMinOn (F p) (C ∩ B) x := by
    intro y hy
    obtain ⟨_,_,_,hBelow⟩ := hExact x ⟨hClose,hxFeas⟩
    have hxV := hBelow a.2 ha.2
    rw [show depths (t,x) = a.1 from scaledDepth_inverse ht.ne' a.1,haOpt] at hxV
    obtain ⟨d,hd,hValue,_⟩ := hExact y hy
    have hBdd : BddBelow (H p '' cappedUnitDirections) := hessian_bddBelow hRoot hCap.1 ht
    have hLe : Q p ≤ V y := hValue ▸ csInf_le hBdd ⟨(depths (t,y),d),hd,rfl⟩
    exact le_of_mul_le_mul_left (le_of_add_le_add_left (hxV.trans hLe)) (pow_pos ht 2)
  have hStationary : fderiv ℝ (F p) (s p) = 0 := depthGradient_eq_zero_iff.mp hsStat
  have hContact := cap_contact_of_has_unique_stationary Metric.isOpen_ball hStrict
    hClose hxFeas hMin hsIn ((hProperties _ hsIn).2.1.differentiableAt (by norm_num)) hStationary
    (fun y hy hDer => ((hProperties y hy).2.2.2.2.mp (depthGradient_eq_zero_iff.mpr hDer)).symm)
  have hDepth : a.1.2 = 1 ↔ x.1 = x.2 := by
    rw [← show depths (t,x) = a.1 from scaledDepth_inverse ht.ne' a.1]
    change 1-t*x.2+t*x.1 = 1 ↔ x.1 = x.2
    constructor
    · intro he
      exact mul_left_cancel₀ ht.ne' (by linarith only [he])
    · intro he
      rw [he]
      ring
  have hEq : x.1 = x.2 ↔ ¬ x.1 < x.2 :=
    ⟨fun h => h ▸ lt_irrefl _,fun h => le_antisymm hxFeas (le_of_not_gt h)⟩
  exact hDepth.trans (hEq.trans ((not_congr (hContact.trans hSgn)).trans not_lt))

/-- The exact contact threshold has a negative slope at zero scale. -/
theorem moving_cap_contact_slope :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*b/(2*A))^((5 : ℝ)⁻¹)
    let M := -k^2 - (k^2*deriv (anchorScaleCoefficient rho) 1 +
      deriv (leadingGap rho) 1/k^3)/(2*D)
    let H (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho/(1-p.1*p.2),p.1^5,x.1,x.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    0 > M ∧ ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ HasDerivAt W M 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ x d : ℝ × ℝ, (x,d) ∈ cappedUnitDirections ∧ H p (x,d) = Q p ∧
          (x.2 = 1 ↔ p.2 ≤ W p.1) ∧
          ∀ y ∈ cappedUnitDirections, H p y = Q p ↔ y.1 = x ∧ (y.2 = d ∨ y.2 = -d)) ∧
      (∀ᶠ t in 𝓝[>] 0, W t < k) := by
  intro readH rho hRoot A b D k M H Q
  obtain ⟨hr,hD⟩ := radial_threshold_data hRoot
  have hD' : 0 < D := hD
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  obtain ⟨hk,hkBal⟩ := SaturatedMovingCapWeakGap.fifth_root_balance hA hb
  have hk' : 0 < k := hk
  let Ap := deriv (fun x => anchorScaleCoefficient x 1) rho
  let bp := deriv (fun x => leadingGap x 1) rho
  have hCoe := coefficients_cap_derivative hr
  have hAmean : deriv (anchorScaleCoefficient rho) 1 = rho*Ap-7*A := by
    have h := (moving_collision_coefficient_derivatives (w := 0) (r := 0) (q := 1) hr).1
    have hh := h.deriv
    have hPath : HasDerivAt (fun t : ℝ => 1-t) (-1) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
    have hDiff : DifferentiableAt ℝ (anchorScaleCoefficient rho) (1 : ℝ) := by
      unfold anchorScaleCoefficient
      fun_prop (disch := norm_num [(sub_pos.mpr hr.2).ne'])
    have hJ := (hDiff.hasDerivAt.comp_of_eq 0 hPath (by simp)).deriv
    change deriv (fun t => anchorScaleCoefficient (movingCap rho (t,0,0,1)) (1-t*1)) 0 = _ at hh
    simp only [movingCap,mul_zero,sub_zero,div_one,mul_one,zero_sub] at hh
    change deriv (fun t : ℝ => anchorScaleCoefficient rho (1-t)) 0 =
      deriv (anchorScaleCoefficient rho) 1*(-1) at hJ
    rw [hJ] at hh
    dsimp only [Ap,A]
    linarith only [hh]
  have hbmean : deriv (leadingGap rho) 1 = rho*bp-2*b := by
    have h := (moving_collision_coefficient_derivatives (w := 0) (r := 0) (q := 1) hr).2
    have hh := h.deriv
    have hPath : HasDerivAt (fun t : ℝ => 1-t) (-1) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
    have hDiff : DifferentiableAt ℝ (leadingGap rho) (1 : ℝ) := by
      have h₂ : 2-rho ≠ 0 := by linarith only [hr.2]
      unfold leadingGap
      fun_prop (disch := norm_num [(sub_pos.mpr hr.2).ne',h₂])
    have hJ := (hDiff.hasDerivAt.comp_of_eq 0 hPath (by simp)).deriv
    change deriv (fun t => leadingGap (movingCap rho (t,0,0,1)) (1-t*1)) 0 = _ at hh
    simp only [movingCap,mul_zero,sub_zero,div_one,mul_one,zero_sub] at hh
    change deriv (fun t : ℝ => leadingGap rho (1-t)) 0 =
      deriv (leadingGap rho) 1*(-1) at hJ
    rw [hJ] at hh
    dsimp only [bp,b]
    linarith only [hh]
  have hFormula : M =
      -(10*A*k^2)/(10*A) + (k^2*(7*A-rho*Ap)+(2*b-rho*bp)/k^3)/(2*D) := by
    dsimp [M]
    rw [hAmean,hbmean]
    have hAA : 10*A ≠ 0 := by positivity
    field_simp [hAA,hA.ne',hD'.ne',hk'.ne']
    ring
  have hMneg : M < 0 := by
    let D₀ := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    obtain ⟨rho₀,hBracket,_,hUnique,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
    have hr₀ : rho = rho₀ := hUnique rho hRoot
    have hSmall : rho ∈ Icc (4/5 : ℝ) (5/6) := by
      rw [hr₀]
      exact ⟨(by norm_num : (4/5:ℝ) ≤ 82224/100000).trans hBracket.1.le,
        hBracket.2.le.trans (by norm_num)⟩
    obtain ⟨_,hLimit⟩ := critical_radial_quadratic_coefficient (m := 1) hr.1 zero_lt_one
      (by simpa using hr.2) (by simpa using hRoot)
    have hCont : ContinuousAt (radialCoefficient rho rho) 1 := by
      unfold radialCoefficient U
      fun_prop (disch := simp [hr.1.ne',(sub_pos.mpr hr.2).ne'])
    have hD₀ : D = D₀ := tendsto_nhds_unique hCont.tendsto
      (by simpa only [mul_one,one_pow] using hLimit)
    let P := 30*rho^2-33*rho+36
    let R := rho^2-2*rho+4
    let a := deriv (anchorScaleCoefficient rho) 1
    let g := rho*(2*rho-2)/R+rho/(2-rho)+rho/(1-rho)-2
    have hAeq : A = P/(1-rho) := by simp [A,P,anchorScaleCoefficient]
    have hAp : Ap = (60*rho-33)/(1-rho)+P/(1-rho)^2 := hCoe.1
    have hbp : bp = b*((2*rho-2)/R+1/(2-rho)+1/(1-rho)) := hCoe.2
    have ha : a = rho*(60*rho-33)/(1-rho)+rho*P/(1-rho)^2-7*A := by
      unfold a
      rw [hAmean,hAp]
      ring
    have hg : deriv (leadingGap rho) 1 = b*g := by
      rw [hbmean,hbp]
      unfold g
      ring
    have hBal : b/k^3 = 2*A*k^2/3 := by
      apply (div_eq_iff (pow_ne_zero 3 hk'.ne')).2
      have hkB : 3*b = 2*A*k^5 := hkBal
      linarith only [show 3*b = (2*A*k^2/3)*k^3*3 by linear_combination hkB]
    have hM : M = -k^2*(1+(a+(2*A/3)*g)/(2*D)) := by
      unfold M
      change -k^2-(k^2*a+deriv (leadingGap rho) 1/k^3)/(2*D) = _
      rw [hg, show b*g/k^3 = (b/k^3)*g by ring, hBal]
      ring
    rw [hM,ha,hD₀,hAeq]
    exact contact_slope_candidate_negative hSmall hk'
  obtain ⟨W,hW₀,hW,hSlope,s,hs₀,hs,hStat,hUnique,hSign⟩ :=
    moving_slope_from_gradient hr hk' hA hD' hkBal.symm (moving_gradient_time_derivative hr hk' hkBal.symm)
  rw [← hFormula] at hSlope
  have hContact := contact_of_stationary_branch hRoot hk' hA hkBal.symm rfl hs₀ hs hStat hUnique hSign
  obtain ⟨_,_,_,hOpt⟩ := MovingCapWeakGap.ContactCurve.moving_cap_contact_curve hRoot
  refine ⟨hMneg,W,hW₀,hW,hSlope,?_,?_⟩
  · filter_upwards [hContact,hOpt] with p hp hOpt
    intro ht
    obtain ⟨x,d,hx,hVal,_,hUniqueOpt⟩ := hOpt ht
    exact ⟨x,d,hx,hVal,hp ht (x,d) hx hVal,hUniqueOpt⟩
  · have hSecant := (hasDerivAt_iff_tendsto_slope_left_right.mp hSlope).2
    have hNeg := hSecant.eventually (Iio_mem_nhds hMneg)
    filter_upwards [self_mem_nhdsWithin, hNeg] with t ht hneg
    rw [slope_def_field, sub_zero, hW₀] at hneg
    rcases div_neg_iff.mp hneg with h | h
    · exact (lt_asymm (show 0 < t from ht) h.2).elim
    · exact sub_neg.mp h.1

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope
