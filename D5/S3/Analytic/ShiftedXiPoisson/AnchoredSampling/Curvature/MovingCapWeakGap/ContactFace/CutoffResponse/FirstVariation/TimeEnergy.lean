/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Stationary motion, moving-offset energy and the time derivative of the face level. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy

noncomputable section

set_option maxHeartbeats 3000000

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope (movingCap_hasDerivAt moving_profile_time_derivative swap_time_and_depth_derivatives)

private theorem stationary_gradient_time_jet {rho k w : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hk : 0 < k) (hScale : 2*anchorScaleCoefficient rho 1*k^5 = 3*leadingGap rho 1) :
    let A (z : ℝ) := anchorScaleCoefficient z 1
    let b (z : ℝ) := leadingGap z 1
    let M := (10*A rho*k*w,
      k^2*(7*A rho-rho*deriv A rho)+(2*b rho-rho*deriv b rho)/k^3)
    HasDerivAt (fun t : ℝ => movingGradient rho ((t,w),(k,w))) M 0 := by
  intro A b M
  let F (v : ℝ × (ℝ × ℝ)) := movingJointProfile rho (v.1,w,v.2)
  let Z : ℝ × ℝ := (k,w)
  have hC := (moving_joint_profile_extension (w := w) (q := w) hrho hk.ne').1
  have hLift : ContDiffAt ℝ 2 (fun v : ℝ × (ℝ × ℝ) => (v.1,w,v.2)) (0,Z) := by fun_prop
  have hF : ContDiffAt ℝ 2 F (0,Z) :=
    (show ContDiffAt ℝ 2 (movingJointProfile rho ∘ fun v : ℝ × (ℝ × ℝ) => (v.1,w,v.2))
      (0,Z) from (hC.of_le (by norm_num)).comp (0,Z) hLift)
  let R (p : ℝ × ℝ) := radialCoefficient p.1 rho p.2
  have hR : DifferentiableAt ℝ R (rho,1) := by
    unfold R radialCoefficient U
    dsimp only
    fun_prop (disch := norm_num [hrho.1.ne',(sub_pos.mpr hrho.2).ne'])
  let T (q : ℝ) := fderiv ℝ R (rho,1) (rho*w,-q)
  have hRder (r q : ℝ) :
      deriv (fun t => radialCoefficient (movingCap rho (t,w,r,q)) rho (1-t*q)) 0 = T q := by
    have hc : HasDerivAt (fun t => movingCap rho (t,w,r,q)) (rho*w) 0 := movingCap_hasDerivAt _ _
    have hm : HasDerivAt (fun t : ℝ => 1-t*q) (-q) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const q).const_sub 1
    exact (hR.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hc.prodMk hm) (by simp [movingCap])).deriv
  let a (q : ℝ) := rho*(w-q)*deriv A rho+7*q*A rho
  let e (q : ℝ) := rho*(w-q)*deriv b rho+2*q*b rho
  let P (x : ℝ × ℝ) := x.1^2*a x.2+(x.2-w)^2*T x.2+e x.2/x.1^3
  have hEv : (fun x : ℝ × ℝ => deriv (fun t => F (t,x)) 0) =ᶠ[𝓝 Z] P := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (Ioi_mem_nhds (show 0 < Z.1 from hk))] with x hx
    exact ((moving_profile_time_derivative (w := w) (q := x.2) hrho
      (show (0:ℝ)<x.1 from hx).ne').deriv).trans (by
      dsimp only [P,a,e]
      rw [hRder])
  have hPC : DifferentiableAt ℝ P Z := by
    unfold P a e T
    fun_prop (disch := exact pow_ne_zero _ hk.ne')
  have hPartial₁ : fderiv ℝ P Z (1,0) = M.1 := by
    let line (r : ℝ) := (r,w)
    have hl : HasDerivAt line (1,0) k := (hasDerivAt_id k).prodMk (hasDerivAt_const k w)
    have h := hPC.hasFDerivAt.comp_hasDerivAt (f := line) k hl
    have hEval : P ∘ line = fun r => r^2*(7*w*A rho)+(2*w*b rho)/(r^3) := by
      funext r
      simp [P,line,a,e]
    rw [hEval] at h
    have hR := (((hasDerivAt_id k).pow 2).mul_const (7*w*A rho)).add
      ((hasDerivAt_const k (2*w*b rho)).div ((hasDerivAt_id k).pow 3) (pow_ne_zero _ hk.ne'))
    have hR' : HasDerivAt (fun r => r^2*(7*w*A rho)+(2*w*b rho)/(r^3))
        (14*w*k*A rho-6*w*b rho/k^4) k := by
      convert hR using 1
      · rfl
      · simp only [id_eq, Pi.pow_apply]
        field_simp [hk.ne']
        ring
    rw [h.unique hR']
    change 14*w*k*A rho-6*w*b rho/k^4 = 10*A rho*k*w
    field_simp [hk.ne']
    dsimp [A,b] at *
    linear_combination 2*w*hScale
  have hPartial₂ : fderiv ℝ P Z (0,1) = M.2 := by
    let line (q : ℝ) := (k,q)
    have hl : HasDerivAt line (0,1) w := (hasDerivAt_const w k).prodMk (hasDerivAt_id w)
    have h := hPC.hasFDerivAt.comp_hasDerivAt (f := line) w hl
    have hTd : DifferentiableAt ℝ T w := by unfold T; fun_prop
    have hD : HasDerivAt (fun q : ℝ => (q-w)^2*T q) 0 w := by
      have hs := (((hasDerivAt_id w).sub_const w).pow 2).mul hTd.hasDerivAt
      convert hs using 1
      · rfl
      · simp
    have ha : HasDerivAt a (7*A rho-rho*deriv A rho) w := by
      have hh := (((hasDerivAt_id w).const_sub w).const_mul rho).mul_const (deriv A rho)
      have hh' := ((hasDerivAt_id w).const_mul 7).mul_const (A rho)
      convert hh.add hh' using 1
      · funext x
        dsimp [a,e]
      · simp
        ring
    have he : HasDerivAt e (2*b rho-rho*deriv b rho) w := by
      have hh := (((hasDerivAt_id w).const_sub w).const_mul rho).mul_const (deriv b rho)
      have hh' := ((hasDerivAt_id w).const_mul 2).mul_const (b rho)
      convert hh.add hh' using 1
      · funext x
        dsimp [a,e]
      · simp
        ring
    have hy : HasDerivAt (P ∘ line) M.2 w := by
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

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve (leadingProfile leading_gradient_derivative)

theorem stationary_contact_germ {rho k : ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) :
    ContDiffAt ℝ 2 x (0,k) ∧ ∀ᶠ w in 𝓝 k, x (0,w) = (k,w) := by
  obtain ⟨_,_,_,_,_,_,_,_,branch,_,hBranch,_,hUnique,hZero⟩ :=
    moving_stationary_branch hRoot hk
  have near : Tendsto (fun p : ℝ × ℝ => (p,x p)) (𝓝 (0,k)) (𝓝 ((0,k),(k,k))) := by
    rw [← hx₀]
    exact tendsto_id.prodMk_nhds hx.tendsto
  have hxEq : x =ᶠ[𝓝 (0,k)] branch := by
    filter_upwards [near.eventually hUnique,hStat] with p hu hstat
    exact (hu.mp hstat).symm
  have line : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝 k) (𝓝 (0,k)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨hBranch.congr_of_eventuallyEq hxEq, ?_⟩
  filter_upwards [line.eventually hxEq,hZero] with w hxw hw
  exact hxw.trans hw

theorem actual_cutoff_contact_root_of_ratio
    {k : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hW₀ : W 0 = k) (hW : ContinuousAt W 0)
    (hx : ContDiffAt ℝ 0 x (0,k)) (hτ : ContDiffAt ℝ 0 τ (0,k))
    (hMatch : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p) :
    ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1 := by
  obtain ⟨O,hO,hOpen,hAt⟩ := mem_nhds_iff.mp hMatch
  have hPath : Tendsto (fun t : ℝ => (t,W t)) (𝓝 0) (𝓝 (0,k)) := by
    rw [← hW₀]
    exact tendsto_id.prodMk_nhds hW.tendsto
  filter_upwards [hPath.eventually (hOpen.mem_nhds hAt),
    hPath.eventually (hx.eventually (by norm_num)),hPath.eventually (hτ.eventually (by norm_num))] with t ht hxt hτt
  let line (w : ℝ) := (t,w)
  have hLine : Tendsto line (𝓝[>] W t) (𝓝 (t,W t)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  let G (w : ℝ) := (x (t,w)).2-(x (t,w)).1
  let K (w : ℝ) := (w-W t)*τ (t,w)
  have hX := hxt.continuousAt.tendsto.comp hLine
  have hL : Tendsto G (𝓝[>] W t) (𝓝 (G (W t))) :=
    (continuous_snd.tendsto _ |>.comp hX).sub (continuous_fst.tendsto _ |>.comp hX)
  have hR : Tendsto K (𝓝[>] W t) (𝓝 (K (W t))) :=
    (tendsto_id.sub_const (W t) |>.mono_left nhdsWithin_le_nhds).mul
      (hτt.continuousAt.tendsto.comp hLine)
  have hEq : G =ᶠ[𝓝[>] W t] K := by
    filter_upwards [hLine.eventually (hOpen.mem_nhds ht),
      self_mem_nhdsWithin (s := Ioi (W t))] with w hw hgt
    have hgt' : W t < w := hgt
    have h := hO hw hgt'.ne'
    change ((x (t,w)).2-(x (t,w)).1)/(w-W t) = τ (t,w) at h
    exact (div_eq_iff (sub_ne_zero.mpr hgt'.ne')).mp h |>.trans (mul_comm _ _)
  have h := tendsto_nhds_unique_of_eventuallyEq hL hR hEq
  exact sub_eq_zero.mp (by simpa [G,K] using h)

theorem contact_ratio_at_zero {k : ℝ} {W : ℝ → ℝ}
    {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hW₀ : W 0 = k) (hτ : ContinuousAt τ (0,k))
    (hxLine : ∀ᶠ w in 𝓝 k, x (0,w) = (k,w))
    (hMatch : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p) :
    τ (0,k) = 1 := by
  have hLine : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝[>] k) (𝓝 (0,k)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hEq : (fun w : ℝ => τ (0,w)) =ᶠ[𝓝[>] k] (fun _ => (1:ℝ)) := by
    filter_upwards [hLine.eventually hMatch,hxLine.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := Ioi k)] with w hm hxw hw
    have hne : w ≠ k := (show k < w from hw).ne'
    have h := hm (show w ≠ W 0 by rwa [hW₀])
    simpa only [hxw,hW₀,div_self (sub_ne_zero.mpr hne)] using h.symm
  exact tendsto_nhds_unique_of_eventuallyEq (hτ.tendsto.comp hLine) tendsto_const_nhds hEq

theorem stationary_branch_time_jet {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {x : ℝ × ℝ → ℝ × ℝ}
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) :
    let A (z : ℝ) := anchorScaleCoefficient z 1
    let b (z : ℝ) := leadingGap z 1
    let D := radialCoefficient rho rho 1
    let m := k^2*(7*A rho-rho*deriv A rho)+(2*b rho-rho*deriv b rho)/k^3
    ∀ᶠ w in 𝓝 k, HasDerivAt (fun t => x (t,w)) (-k*w,-m/(2*D)) 0 := by
  intro A b D m
  have hx := (stationary_contact_germ hRoot hkDef hx₀ hx hStat).1
  have hxLine := (stationary_contact_germ hRoot hkDef hx₀ hx.continuousAt hStat).2
  obtain ⟨hRho,hA,_,hD,hk,hScale,_,_,_⟩ := moving_stationary_branch hRoot hkDef
  have hAxis : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝 k) (𝓝 (0,k)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨U,hStatOpen,hUo,hU⟩ := mem_nhds_iff.mp hStat
  filter_upwards [hxLine,hAxis.eventually (hx.eventually (by simp)),
    hAxis.eventually (hUo.mem_nhds hU)] with w hxw hxs hw
  let F := movingGradient rho
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((0,w),(k,w))
  let time (t : ℝ) := (t,w)
  let s (t : ℝ) := x (t,w)
  have hs : HasDerivAt s (deriv s 0) 0 := by
    have hTime : ContDiffAt ℝ 2 time 0 := by unfold time; fun_prop
    exact (hxs.comp 0 hTime).differentiableAt (by simp) |>.hasDerivAt
  have ht : HasDerivAt time (1,0) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 w)
  have hF : DifferentiableAt ℝ F p₀ := by
    exact (moving_gradient_smooth (rho := rho) (w := w) (q := w) hRho hk.ne').differentiableAt (by simp)
  have hp : HasDerivAt (fun t => (time t,s t)) ((1,0),deriv s 0) 0 := ht.prodMk hs
  have hComp := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp [p₀,time,s,hxw])
  have hZero : HasDerivAt (fun t => F (time t,s t)) 0 0 := by
    apply (hasDerivAt_const 0 (0 : ℝ × ℝ)).congr_of_eventuallyEq
    filter_upwards [ht.continuousAt.eventually (hUo.mem_nhds hw)] with t ht'
    exact hStatOpen ht'
  have hsum := hComp.unique hZero
  have hFixed := stationary_gradient_time_jet (w := w) hRho hk hScale
  have hHold : HasDerivAt (fun t => (time t,(k,w))) ((1,0),(0,0)) 0 :=
    ht.prodMk (hasDerivAt_const 0 (k,w))
  have hDTime : fderiv ℝ F p₀ ((1,0),(0,0)) = (10*A rho*k*w,m) :=
    (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hHold rfl).unique hFixed
  have hProfile : (fun y : ℝ × ℝ => movingJointProfile rho (0,w,y)) =
      leadingProfile (A rho) (b rho) D w := by
    funext y
    rw [moving_joint_profile_zero hRho]
    unfold leadingProfile A b D
    ring
  have hPlane : (fun y : ℝ × ℝ => F ((0,w),y)) =
      depthGradient (leadingProfile (A rho) (b rho) D w) := by
    funext y
    change depthGradient (fun z : ℝ × ℝ => movingJointProfile rho (0,w,z)) y = _
    rw [hProfile]
  have hDZ (e : ℝ × ℝ) : fderiv ℝ F p₀ ((0,0),e) =
      (10*A rho*e.1,2*D*e.2) := by
    let lift (y : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((0,w),y)
    have hl : HasFDerivAt lift (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) (k,w) :=
      (hasFDerivAt_const ((0:ℝ),w) (k,w)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (k,w))
    have hcomp := hF.hasFDerivAt.comp (k,w) hl
    change HasFDerivAt (fun y : ℝ × ℝ => F ((0,w),y)) _ (k,w) at hcomp
    rw [hPlane] at hcomp
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L e)
      (hcomp.unique (leading_gradient_derivative hk hScale))
  change fderiv ℝ F p₀ ((1,0),deriv s 0) = 0 at hsum
  have he : ((1,0),deriv s 0) = (((1,0),(0,0)) : (ℝ × ℝ) × (ℝ × ℝ)) + ((0,0),deriv s 0) := by
    simp
  rw [he,map_add,hDTime,hDZ] at hsum
  have hfst : 10*A rho*k*w+10*A rho*(deriv s 0).1 = 0 := congrArg Prod.fst hsum
  have hsnd : m+2*D*(deriv s 0).2 = 0 := congrArg Prod.snd hsum
  have hder : deriv s 0 = (-k*w,-m/(2*D)) := by
    apply Prod.ext
    · change (deriv s 0).1 = -k*w
      apply mul_left_cancel₀ (show 10*A rho ≠ 0 by positivity)
      linear_combination hfst
    · dsimp
      field_simp [show D ≠ 0 from hD.ne']
      linarith only [hsnd]
  exact hder ▸ hs

end

section

open Filter
open scoped Topology

private noncomputable def stationaryTimeProfile (A D k alpha gamma beta r q : ℝ) : ℝ :=
  r^2*(7*k*A+alpha*(q-k))+(q-k)^2*(7*k*D+beta*(q-k))+
    (2*k*(2*A*k^5/3)+gamma*(q-k))/r^3-
    k^2*(2*A*r-3*(2*A*k^5/3)/r^4)-(k^2*alpha+gamma/k^3)*(q-k)

private noncomputable def timeEnergyExtension (A D k alpha gamma beta : ℝ) (q : ℝ × ℝ) (d : ℝ) : ℝ :=
  let s := d*q.1/k
  A*k*q.1^2*(105+260*s+260*s^2+120*s^3+21*s^4)/(3*(1+s)^4)+
    q.1*q.2*(alpha*k*(2+s)-gamma/k^4*(3+3*s+s^2)/(1+s)^3)+
    q.2^2*(7*k*D+beta*d*q.2)

private theorem stationary_time_profile_energy_quotient {A D k alpha gamma beta : ℝ}
    (hk : k ≠ 0) (q : ℝ × ℝ) :
    Tendsto (fun d => (stationaryTimeProfile A D k alpha gamma beta (k+d*q.1) (k+d*q.2) -
      stationaryTimeProfile A D k alpha gamma beta k k)/d^2)
      (𝓝[≠] 0) (𝓝 (35*k*A*q.1^2+(2*k*alpha-3*gamma/k^4)*q.1*q.2+7*k*D*q.2^2)) := by
  let extension := timeEnergyExtension A D k alpha gamma beta q
  have hContinuous : ContinuousAt extension 0 := by
    unfold extension timeEnergyExtension
    fun_prop (disch := simp)
  have hAt : extension 0 = 35*k*A*q.1^2+(2*k*alpha-3*gamma/k^4)*q.1*q.2+7*k*D*q.2^2 := by
    unfold extension timeEnergyExtension
    simp
    ring
  rw [← hAt]
  apply (hContinuous.continuousWithinAt : ContinuousWithinAt extension {0}ᶜ 0).congr'
  have hR : ∀ᶠ d : ℝ in 𝓝 (0:ℝ), k+d*q.1 ≠ 0 := by
    exact (show ContinuousAt (fun d : ℝ => k+d*q.1) 0 by fun_prop).eventually_ne
      (by simpa using hk)
  filter_upwards [hR.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hr hd
  have hne : d ≠ 0 := hd
  let s := d*q.1/k
  have hs : k*(1+s) = k+d*q.1 := by
    dsimp [s]
    field_simp
  have hse : 1+s ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hs
    exact hr hs.symm
  have hsd : d*q.1 = k*s := by linarith only [hs]
  symm
  change (stationaryTimeProfile A D k alpha gamma beta (k+d*q.1) (k+d*q.2) -
      stationaryTimeProfile A D k alpha gamma beta k k)/d^2 =
    A*k*q.1^2*(105+260*s+260*s^2+120*s^3+21*s^4)/(3*(1+s)^4)+
      q.1*q.2*(alpha*k*(2+s)-gamma/k^4*(3+3*s+s^2)/(1+s)^3)+
      q.2^2*(7*k*D+beta*d*q.2)
  apply (div_eq_iff (pow_ne_zero _ hne)).2
  unfold stationaryTimeProfile
  rw [← hs]
  rw [show ∀ C V E B : ℝ, (A*k*q.1^2*C/V+q.1*q.2*E+q.2^2*B)*d^2 =
      A*k*(d*q.1)^2*C/V+(d*q.1)*(d*q.2)*E+(d*q.2)^2*B from by intros; ring]
  rw [hsd]
  field_simp [hk,hse]
  ring

end

section

open Set Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap MovingCapWeakGap.ContactProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope (movingCap_hasDerivAt)

private theorem radial_coefficient_moving_contact_time_jet {rho k : ℝ} (hρ : rho ∈ Ioo 0 1) :
    HasDerivAt (fun t => radialCoefficient (movingCap rho (t,k,k,k)) rho (1-t*k))
      (7*k*radialCoefficient rho rho 1) 0 := by
  let cap (t : ℝ) := movingCap rho (t,k,k,k)
  have hcap : HasDerivAt cap (rho*k) 0 := movingCap_hasDerivAt rho k
  have hcap0 : cap 0 = rho := by simp [cap,movingCap]
  have hContact : ∀ᶠ t in nhds 0, cap t*(1-t*k) = rho := by
    have hd : ContinuousAt (fun t : ℝ => 1-t*k) 0 := by fun_prop
    filter_upwards [hd.tendsto.eventually (IsOpen.mem_nhds isOpen_ne
      (show (1-(0:ℝ)*k) ≠ 0 by simp))] with t ht
    exact div_mul_cancel₀ _ ht
  have hρ0 : rho ≠ 0 := hρ.1.ne'
  have hNotice := (hcap.pow 7).div_const (rho^7)
    |>.mul_const (radialCoefficient rho rho 1)
  have hDerivative : 7 * cap 0 ^ (7 - 1) * (rho * k) / rho ^ 7 *
      radialCoefficient rho rho 1 = 7*k*radialCoefficient rho rho 1 := by
    rw [hcap0]
    field_simp
  change HasDerivAt _ (7 * cap 0 ^ (7 - 1) * (rho * k) / rho ^ 7 *
    radialCoefficient rho rho 1) 0 at hNotice
  rw [hDerivative] at hNotice
  apply hNotice.congr_of_eventuallyEq
  filter_upwards [hContact] with t h
  change radialCoefficient (cap t) rho (1-t*k) =
    cap t ^ 7 / rho ^ 7 * radialCoefficient rho rho 1
  unfold radialCoefficient
  simp only [mul_one, h, sub_self]
  field_simp [hρ0, U, sub_ne_zero.mpr hρ.2.ne']

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope (movingCap_hasDerivAt moving_profile_time_derivative)

private theorem moving_profile_along_stationary_velocity
    {rho k : ℝ} {r q : ℝ} {z : ℝ → ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) (hr : r ≠ 0)
    (hDne : radialCoefficient rho rho 1 ≠ 0)
    (hScale : 2*anchorScaleCoefficient rho 1*k^5 = 3*leadingGap rho 1) :
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let α := 7*A-rho*deriv (fun s => anchorScaleCoefficient s 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun s => leadingGap s 1) rho
    let β := fderiv ℝ (fun p : ℝ × ℝ => radialCoefficient p.1 rho p.2) (rho,1) (0,-1)
    z 0 = (r,q) →
    HasDerivAt z (-k^2,-(k^2*α+γ/k^3)/(2*D)) 0 →
    HasDerivAt (fun t => movingJointProfile rho (t,k,z t))
      (stationaryTimeProfile A D k α γ β r q) 0 := by
  intro A D α γ β hz₀ hz
  let b := leadingGap rho 1
  let R (v : ℝ × ℝ) := radialCoefficient v.1 rho v.2
  have hR : DifferentiableAt ℝ R (rho,1) := by
    unfold R radialCoefficient U
    dsimp only
    fun_prop (disch := norm_num [hRho.1.ne',(sub_pos.mpr hRho.2).ne'])
  have hRad (r' q' : ℝ) :
      HasDerivAt (fun t => radialCoefficient (movingCap rho (t,k,r',q')) rho (1-t*q'))
        (fderiv ℝ R (rho,1) (rho*k,-q')) 0 := by
    have hc : HasDerivAt (fun t => movingCap rho (t,k,r',q')) (rho*k) 0 :=
      movingCap_hasDerivAt _ _
    have hm : HasDerivAt (fun t => 1-t*q') (-q') 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const q').const_sub 1
    let pair (t : ℝ) := (movingCap rho (t,k,r',q'),1-t*q')
    have hPair : HasDerivAt pair (rho*k,-q') 0 := hc.prodMk hm
    have hOrigin : (rho,1) = pair 0 := by simp [pair,movingCap]
    change HasDerivAt (R ∘ pair) (fderiv ℝ R (rho,1) (rho*k,-q')) 0
    exact hR.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPair hOrigin
  have hRad₀ := (hRad k k).unique (radial_coefficient_moving_contact_time_jet (k := k) hRho)
  have hRadComp : fderiv ℝ R (rho,1) (rho*k,-q) = 7*k*D+β*(q-k) := by
    rw [show (rho*k,-q) = ((rho*k,-k) : ℝ × ℝ)+(q-k) • ((0,-1) : ℝ × ℝ) by
      ext <;> simp <;> ring, map_add, map_smul, hRad₀]
    change _ + (q-k)*β = _
    ring
  let F (v : ℝ × (ℝ × ℝ)) := movingJointProfile rho (v.1,k,v.2)
  let v := (-k^2,-(k^2*α+γ/k^3)/(2*D))
  let o : ℝ × (ℝ × ℝ) := (0,(r,q))
  have hF : DifferentiableAt ℝ F o := by
    have hS := (moving_joint_profile_smooth (w := k) (q := q) hRho hr).1
    let lift (v : ℝ × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1,k,v.2)
    have hIn : ContDiffAt ℝ 3 lift o := by unfold lift; fun_prop
    have hSmooth : ContDiffAt ℝ 3 (movingJointProfile rho ∘ lift) o := hS.comp o hIn
    exact hSmooth.differentiableAt (by simp)
  have hTime := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (r,q))
  have hPath := (hasDerivAt_id (0:ℝ)).prodMk hz
  have hLine := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPath
    (by simp [o,hz₀])
  have hFixed := hF.hasFDerivAt.comp_hasDerivAt 0 hTime
  have hTimeFormula := moving_profile_time_derivative (w := k) (r := r) (q := q) hRho hr
  have hT : fderiv ℝ F o (1,0) =
      r^2*(7*k*A+α*(q-k))+(q-k)^2*(7*k*D+β*(q-k))+(2*k*b+γ*(q-k))/r^3 := by
    change HasDerivAt (fun t => movingJointProfile rho (t,k,r,q))
      (fderiv ℝ F o (1,0)) 0 at hFixed
    rw [hFixed.unique hTimeFormula]
    rw [(hRad r q).deriv,hRadComp]
    dsimp [A,α,b,γ]
    ring
  have hLead : (fun z : ℝ × ℝ => F (0,z)) =
      fun z => A*z.1^2+D*(z.2-k)^2+b/z.1^3 := by
    funext z
    rw [show F (0,z) = movingJointProfile rho (0,k,z) by rfl,moving_joint_profile_zero hRho]
    ring
  let depth (s : ℝ) : ℝ × (ℝ × ℝ) := (0,(r,q)+s • v)
  have hDepthPath : HasDerivAt depth (0,v) 0 := by
    simpa only [depth, id_eq, one_smul] using
      (hasDerivAt_const 0 (0:ℝ)).prodMk
        (((hasDerivAt_id (0:ℝ)).smul_const v).const_add (r,q))
  have hDepth := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hDepthPath (by simp [depth,o])
  change HasDerivAt (fun s => F (0,(r,q)+s • v)) (fderiv ℝ F o (0,v)) 0 at hDepth
  simp_rw [congrFun hLead] at hDepth
  have hRPath : HasDerivAt (fun t => r+t*v.1) v.1 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add r)
  have hQPath : HasDerivAt (fun t => q+t*v.2) v.2 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add q)
  have hJ := (((hRPath.pow 2).const_mul A).add
    (((hQPath.sub_const k).pow 2).const_mul D)).add
    ((hasDerivAt_const (0:ℝ) b).div (hRPath.pow 3) (by simpa using pow_ne_zero 3 hr))
  have hJ' : HasDerivAt
      (fun s : ℝ => A*((r,q)+s • v).1^2+D*(((r,q)+s • v).2-k)^2+b/((r,q)+s • v).1^3)
      (v.1*(2*A*r-3*b/r^4)+v.2*(2*D*(q-k))) 0 := by
    convert hJ using 1
    simp only [Pi.pow_apply, zero_mul, add_zero, zero_sub, Nat.cast_ofNat]
    norm_num
    field_simp [hr]
    ring
  have hD' := hDepth.unique hJ'
  have hSum : (1,v) = ((1,0) : ℝ × (ℝ × ℝ))+(0,v) := by simp
  change HasDerivAt (fun t => movingJointProfile rho (t,k,z t)) (fderiv ℝ F o (1,v)) 0 at hLine
  rw [hSum,map_add,hT,hD'] at hLine
  have hBal : b=2*A*k^5/3 := by
    dsimp [b,A]
    linarith only [hScale]
  convert hLine using 1
  unfold stationaryTimeProfile v
  rw [hBal]
  have hD : D ≠ 0 := hDne
  field_simp [hk,hr,hD]
  ring

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactFace.UpperFaceMinimum
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry (CapRotation)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry (axis_coordinates_smooth)
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

private theorem actual_centered_energy_time_jet
    {rho k : ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (q : ℝ × ℝ) :
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let α := 7*A-rho*deriv (fun s => anchorScaleCoefficient s 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun s => leadingGap s 1) rho
    HasDerivAt (fun t => energyAverage rho ((t,k,x (t,k)),0,q))
      (35*k*A*q.1^2+(2*k*α-3*γ/k^4)*q.1*q.2+7*k*D*q.2^2) 0 := by
  intro A D α γ
  obtain ⟨hRho,_,_,hD,hkPos,hScale,_⟩ := moving_stationary_branch hRoot hk
  let β := fderiv ℝ (fun p : ℝ × ℝ => radialCoefficient p.1 rho p.2) (rho,1) (0,-1)
  let J := stationaryTimeProfile A D k α γ β
  let chart (p : ℝ × ℝ) : ChartParameter := ((p.1,k,x (p.1,k)),p.2,q)
  let F := energyAverage rho ∘ chart
  let o : ℝ × ℝ := (0,0)
  have hChart₀ : chart o = ((0,k,k,k),0,q) := by simp [chart,o,hx₀]
  have hChart : ContDiffAt ℝ 1 chart o := by
    have hLift : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.1,k)) o := by fun_prop
    have hX : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => x (p.1,k)) o :=
      (hx.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).comp o hLift
    have hLeft : ContDiffAt ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) o := by fun_prop
    have hRight : ContDiffAt ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) o := by fun_prop
    exact (hLeft.prodMk (contDiffAt_const.prodMk hX)).prodMk
      (hRight.prodMk contDiffAt_const)
  have hF : ContDiffAt ℝ 1 F o := by
    have hEnergy : ContDiffAt ℝ 1 (energyAverage rho) (chart o) := by
      rw [hChart₀]
      exact actual_energy_has_smooth_hessian_average hRho hkPos.ne' q
    exact hEnergy.comp o hChart
  let readTime (d : ℝ) := fderiv ℝ F (0,d) (1,0)
  have hReadContinuous : ContinuousAt readTime 0 := by
    have hFlip : Continuous fun d : ℝ => ((0:ℝ),d) := by fun_prop
    have h := (hF.continuousAt_fderiv (by simp)).comp_of_eq hFlip.continuousAt rfl
    exact h.clm_apply continuousAt_const
  have hQuot := hChart.continuousAt.tendsto.eventually (by
    rw [hChart₀]
    exact full_chart_quotients_match_averages hRho hkPos.ne' q)
  have hTP : Continuous fun p : ℝ × ℝ => (p.1,k) := by fun_prop
  have hExactly : ∀ᶠ p in 𝓝 o, p.2 ≠ 0 → F p =
      normalizedReferenceExcess rho k (p.1,x (p.1,k),x (p.1,k)+p.2 • q)/p.2^2 := by
    filter_upwards [hQuot,hTP.continuousAt.tendsto.eventually hStat] with p hp hS
    intro hd
    exact (hp hd hS).1.symm
  have hAtVel : HasDerivAt (fun t => x (t,k)) (-k^2,-(k^2*α+γ/k^3)/(2*D)) 0 := by
    have h := (stationary_branch_time_jet hRoot hk hx₀ hx.continuousAt hStat).self_of_nhds
    convert h using 1
    simp only [A,D,α,γ]
    congr 1
    ring
  have hRef := moving_profile_along_stationary_velocity hRho hkPos.ne' hkPos.ne'
    hD.ne' hScale hx₀ hAtVel
  let shift (d t : ℝ) := x (t,k)+d • q
  let capData (d t : ℝ) : CapRotation := (t,k,x (t,k),shift d t)
  have hCapData : ContinuousAt (fun d : ℝ => capData d 0) 0 := by
    unfold capData shift
    fun_prop
  have hAtCap : capData 0 0 = (0,k,(k,k),(k,k)) := by simp [capData,shift,hx₀]
  let correction (p : CapRotation) : ℝ :=
    let ref : Param := (p.1,p.2.1,p.2.2.1)
    let sample : Param := (p.1,p.2.1,p.2.2.2)
    eigenvalueGap rho sample *
      (axisScaledMean rho sample*axisGapCoord rho ref -
        axisGapCoord rho sample*axisScaledMean rho ref)^2
  have hCorrection : ContDiffAt ℝ 1 correction (capData 0 0) := by
    rw [hAtCap]
    let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
    let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
    let b₀ : CapRotation := (0,k,(k,k),(k,k))
    have href : ContDiffAt ℝ 1 ref b₀ := by unfold ref; fun_prop
    have hsample : ContDiffAt ℝ 1 sample b₀ := by unfold sample; fun_prop
    obtain ⟨_,_,hMean,hGap⟩ := axis_coordinates_smooth hRho hkPos.ne'
    have hm := hMean.of_le (by simp : (1 : WithTop ℕ∞) ≤ 3)
    have hg := hGap.of_le (by simp : (1 : WithTop ℕ∞) ≤ 3)
    have hEig := (eigenvalueGap_smooth hRho hkPos.ne').of_le (by simp : (1 : WithTop ℕ∞) ≤ 3)
    exact (hEig.comp b₀ hsample).mul ((((hm.comp b₀ hsample).mul (hg.comp b₀ href)).sub
      ((hg.comp b₀ hsample).mul (hm.comp b₀ href))).pow 2)
  have hLine : Tendsto (fun d : ℝ => ((0:ℝ),d)) (𝓝 0) (𝓝 o) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨U,hUExact,hUOpen,hU₀⟩ := mem_nhds_iff.mp hExactly
  have hR : ∀ᶠ d : ℝ in 𝓝 (0:ℝ), k+d*q.1 ≠ 0 := by
    exact (show ContinuousAt (fun d : ℝ => k+d*q.1) 0 by fun_prop).eventually_ne
      (by simpa using hkPos.ne')
  have hMatch : readTime =ᶠ[𝓝[≠] 0]
      fun d => (J (k+d*q.1) (k+d*q.2)-J k k)/d^2 := by
    filter_upwards [
      (hLine.eventually (hUOpen.mem_nhds hU₀)).filter_mono nhdsWithin_le_nhds,
      (hLine.eventually (hF.eventually (by simp))).filter_mono nhdsWithin_le_nhds,
      (hCapData.tendsto.eventually (hCorrection.eventually (by simp))).filter_mono nhdsWithin_le_nhds,
      hR.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hdU hdDiff hdC hr hd
    have hd0 : d ≠ 0 := hd
    have hShift₀ : shift d 0 = (k+d*q.1,k+d*q.2) := by
      ext <;> simp [shift,hx₀,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    have hShift := hAtVel.add_const (d • q)
    have hSample := moving_profile_along_stationary_velocity hRho hkPos.ne' hr
      hD.ne' hScale hShift₀ hShift
    have hCapTime : DifferentiableAt ℝ (capData d) 0 := by
      have hxD := hAtVel.differentiableAt
      have hsD := hShift.differentiableAt
      have hkD : DifferentiableAt ℝ (fun _ : ℝ => k) 0 := differentiableAt_const k
      exact differentiableAt_id.prodMk (hkD.prodMk (hxD.prodMk hsD))
    have hCorrectionTime : DifferentiableAt ℝ (correction ∘ capData d) 0 :=
      (hdC.differentiableAt (by simp)).comp 0 hCapTime
    have hT2 : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
      convert (hasDerivAt_id (0:ℝ)).pow 2 using 1
      · rfl
      · norm_num
    have hRemainder : HasDerivAt (fun t : ℝ => t^2*correction (capData d t)) 0 0 := by
      have h := hT2.mul hCorrectionTime.hasDerivAt
      change HasDerivAt (fun t : ℝ => t^2*correction (capData d t)) _ 0 at h
      simpa only [zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, mul_zero] using h
    have hAll : HasDerivAt
        (fun t => normalizedReferenceExcess rho k (t,x (t,k),shift d t)/d^2)
        ((J (k+d*q.1) (k+d*q.2)-J k k)/d^2) 0 := by
      have h := ((hSample.sub hRef).add hRemainder).div_const (d^2)
      simpa only [J,add_zero,normalizedReferenceExcess, correction, capData,
        Pi.add_apply, Pi.sub_apply, mul_assoc] using h
    have hT : HasDerivAt (fun t : ℝ => (t,d)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 d)
    have hActual := (hdDiff.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hT
    have hHess : HasDerivAt (fun t => F (t,d)) ((J (k+d*q.1) (k+d*q.2)-J k k)/d^2) 0 := by
      apply hAll.congr_of_eventuallyEq
      filter_upwards [hT.continuousAt.tendsto.eventually (hUOpen.mem_nhds hdU)] with t ht
      exact hUExact ht hd0
    exact hActual.unique hHess
  have hLimit := stationary_time_profile_energy_quotient (A := A) (D := D)
    (alpha := α) (gamma := γ) (beta := β) hkPos.ne' q
  have hRead : readTime 0 = _ := tendsto_nhds_unique hReadContinuous.continuousWithinAt
    (hLimit.congr' hMatch.symm)
  have hAxis : HasDerivAt (fun t : ℝ => (t,(0:ℝ))) (1,0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
  have hResult := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hAxis rfl
  change HasDerivAt _ (readTime 0) 0 at hResult
  rw [hRead] at hResult
  exact hResult

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

private theorem actual_energy_offset_jet {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (q : ℝ × ℝ) :
    HasDerivAt (fun d => energyAverage rho ((0,k,k,k),d,q))
      (-(20/3)*anchorScaleCoefficient rho 1*q.1^3/k) 0 := by
  obtain ⟨hRho,_,_,_,hkPos,hBalance,_,_,s,hs₀,_,hsg,_,_⟩ :=
    moving_stationary_branch hRoot hk
  have hStationary : movingGradient rho ((0,k),(k,k)) = 0 := by
    simpa only [hs₀] using hsg.self_of_nhds
  let j (d : ℝ) : ChartParameter := ((0,k,k,k),d,q)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let z (d : ℝ) := d*q.1/k
  let rat (d : ℝ) := A*q.1^2*(3*(z d)^3+15*(z d)^2+25*z d+15)/(3*(1+z d)^3)+D*q.2^2
  have hj : ContinuousAt j 0 := by unfold j; fun_prop
  have hEnergy : ContinuousAt (energyAverage rho ∘ j) 0 :=
    (actual_energy_has_smooth_hessian_average hRho hkPos.ne' q).continuousAt.comp_of_eq hj rfl
  have hz : HasDerivAt z (q.1/k) 0 := by
    simpa [z] using (((hasDerivAt_id (0:ℝ)).mul_const q.1).div_const k)
  have hz₀ : z 0 = 0 := by simp [z]
  have hDen : 3*(1+z 0)^3 ≠ 0 := by simp [hz₀]
  have hRat : HasDerivAt rat (-(20/3)*A*q.1^3/k) 0 := by
    have hN := ((((hz.pow 3).const_mul 3).add ((hz.pow 2).const_mul 15)).add
      (hz.const_mul 25)).add_const 15
    have h := ((((hN.const_mul (A*q.1^2)).div
      (((hz.const_add 1).pow 3).const_mul 3) hDen)).add_const (D*q.2^2))
    convert h using 1
    simp only [Pi.pow_apply, Pi.add_apply, hz₀]
    norm_num
    ring
  have hj' := hj.tendsto.eventually (full_chart_quotients_match_averages hRho hkPos.ne' q)
  have hs : ∀ᶠ d : ℝ in 𝓝 0, k+d*q.1 ≠ 0 := by
    exact (show Continuous (fun d : ℝ => k+d*q.1) by fun_prop).continuousAt.eventually_ne
      (by simpa using hkPos.ne')
  have hEq : energyAverage rho ∘ j =ᶠ[𝓝[≠] 0] rat := by
    filter_upwards [hj'.filter_mono nhdsWithin_le_nhds,hs.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with d hq hs hd
    exact ((hq hd hStationary).1).symm.trans
      (zero_scale_normalized_energy_rational_extension hRho hkPos.ne' hd hs hBalance)
  have hAt : energyAverage rho (j 0) = rat 0 :=
    tendsto_nhds_unique hEnergy.continuousWithinAt
      (hRat.continuousAt.continuousWithinAt.congr' hEq.symm)
  apply hRat.congr_of_eventuallyEq
  filter_upwards [eventually_nhdsWithin_iff.mp hEq] with d hd
  by_cases he : d = 0
  · subst d
    exact hAt
  · exact hd he

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

theorem actual_energy_chart_time_jet
    {rho k s : ℝ} {x : ℝ × ℝ → ℝ × ℝ} {gap : ℝ → ℝ} {dir : ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hGap₀ : gap 0 = 0) (hGap : HasDerivAt gap s 0)
    {q v : ℝ × ℝ} (hDir₀ : dir 0 = q) (hDir : HasDerivAt dir v 0) :
    let A := anchorScaleCoefficient rho 1
    let H := 5*A
    let D := radialCoefficient rho rho 1
    let α := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
    HasDerivAt (fun t => energyAverage rho ((t,k,x (t,k)),gap t,dir t))
      (7*k*H*q.1^2+(2*k*α-3*γ/k^4)*q.1*q.2+7*k*D*q.2^2 -
        s*(4/3)*H*q.1^3/k + 2*H*q.1*v.1+2*D*q.2*v.2) 0 := by
  intro A H D α γ
  have hx := (stationary_contact_germ hRoot hk hx₀ hx hStat).1
  obtain ⟨hRho,_,_,_,hkPos,_,_⟩ := moving_stationary_branch hRoot hk
  let p₀ : ChartParameter := ((0,k,k,k),0,q)
  let L := fderiv ℝ (energyAverage rho) p₀
  have hSmooth : ContDiffAt ℝ 1 (energyAverage rho) p₀ :=
    actual_energy_has_smooth_hessian_average hRho hkPos.ne' q
  have hL := (hSmooth.differentiableAt (by simp)).hasFDerivAt
  let base (t : ℝ) : ℝ × ℝ × ℝ × ℝ := (t,k,x (t,k))
  have hBase₀ : base 0 = (0,k,k,k) := by simp [base,hx₀]
  have hX : DifferentiableAt ℝ (fun t : ℝ => x (t,k)) 0 := by
    have hPath : HasDerivAt (fun t : ℝ => (t,k)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 k)
    exact (hx.differentiableAt (by simp)).comp 0 hPath.differentiableAt
  have hBase : HasDerivAt base (deriv base 0) 0 := by
    have hkD : DifferentiableAt ℝ (fun _ : ℝ => k) 0 := differentiableAt_const k
    exact (differentiableAt_id.prodMk (hkD.prodMk hX)).hasDerivAt
  have hCombined : HasDerivAt (fun t => (base t,gap t,dir t)) (deriv base 0,s,v) 0 :=
    hBase.prodMk (hGap.prodMk hDir)
  have hActual := hL.comp_hasDerivAt_of_eq 0 hCombined
    (by simp [p₀,hBase₀,hGap₀,hDir₀])
  have hT : L (deriv base 0,0,0) =
      35*k*A*q.1^2+(2*k*α-3*γ/k^4)*q.1*q.2+7*k*D*q.2^2 := by
    have hPath : HasDerivAt (fun t => (base t,(0:ℝ),q)) (deriv base 0,0,0) 0 :=
      hBase.prodMk (hasDerivAt_const 0 ((0:ℝ),q))
    exact (hL.comp_hasDerivAt_of_eq 0 hPath (by simp [p₀,hBase₀])).unique
      (actual_centered_energy_time_jet hRoot hk hx₀ hx hStat q)
  have hOffset : L (0,1,0) = -(20/3)*A*q.1^3/k := by
    have hPath : HasDerivAt (fun d : ℝ => (((0,k,k,k) : ℝ × ℝ × ℝ × ℝ),d,q))
        (0,1,0) 0 :=
      (hasDerivAt_const 0 ((0,k,k,k) : ℝ × ℝ × ℝ × ℝ)).prodMk
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 q))
    have h := hL.comp_hasDerivAt_of_eq 0 hPath rfl
    exact h.unique (actual_energy_offset_jet hRoot hk q)
  have hDirection : L (0,0,v) = 2*H*q.1*v.1+2*D*q.2*v.2 := by
    let j (t : ℝ) : ChartParameter := ((0,k,k,k),0,dir t)
    have hPath : HasDerivAt j (0,0,v) 0 :=
      (hasDerivAt_const 0 (((0,k,k,k) : ℝ × ℝ × ℝ × ℝ))).prodMk
        ((hasDerivAt_const 0 (0:ℝ)).prodMk hDir)
    have hF := hL.comp_hasDerivAt_of_eq 0 hPath (by simp [p₀,j,hDir₀])
    have hFormula : (energyAverage rho ∘ j) = fun t => H*(dir t).1^2+D*(dir t).2^2 := by
      funext t
      exact energy_average_at_contact hRoot hk (dir t)
    rw [hFormula] at hF
    have hFirst : HasDerivAt (fun t => (dir t).1) v.1 0 := hDir.fst
    have hSecond : HasDerivAt (fun t => (dir t).2) v.2 0 := hDir.snd
    have h' := ((hFirst.pow 2).const_mul H).add ((hSecond.pow 2).const_mul D)
    have hq := hF.unique h'
    simpa [hDir₀, mul_assoc, mul_left_comm, mul_comm] using hq
  have hSum : ((deriv base 0,s,v) : ChartParameter) =
      (deriv base 0,0,0)+(s • ((0,1,0) : ChartParameter))+(0,0,v) := by
    simp
  change HasDerivAt _ (L (deriv base 0,s,v)) 0 at hActual
  rw [hSum,map_add,map_add,map_smul,hT,hOffset,hDirection] at hActual
  convert hActual using 1
  · rfl
  · simp only [H, smul_eq_mul]
    ring

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope (swap_time_and_depth_derivatives)

private theorem smooth_quotient_time_slope
    {k rate : ℝ} {W : ℝ → ℝ} {G τ : ℝ × ℝ → ℝ}
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hG : ContDiffAt ℝ 2 G (0,k)) (hτ : ContDiffAt ℝ 1 τ (0,k))
    (hτBase : ∀ᶠ w in 𝓝 k, τ (0,w) = 1)
    (hGForm : ∀ᶠ p in 𝓝 (0,k), G p = (p.2-W p.1)*τ p)
    (hMixed : HasDerivAt (fun w => deriv (fun t => G (t,w)) 0) rate k) :
    HasDerivAt (fun t => τ (t,k)) rate 0 := by
  let d (t : ℝ) := k-W t
  let h (t : ℝ) := deriv (fun w => τ (t,w)) k
  let q (t : ℝ) := deriv (fun w => G (t,w)) k
  have hTime : Tendsto (fun t : ℝ => (t,k)) (𝓝 0) (𝓝 (0,k)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hNear := hTime.eventually (hτ.eventually (by simp))
  obtain ⟨U,hUdata,hUo,hU⟩ := mem_nhds_iff.mp hGForm
  have hQual : q =ᶠ[𝓝 0] fun t => τ (t,k)+d t*h t := by
    filter_upwards [hNear,hTime.eventually (hUo.mem_nhds hU)] with t ht hIn
    let wline (w : ℝ) := (t,w)
    have hLine : HasDerivAt wline (0,1) k :=
      (hasDerivAt_const k t).prodMk (hasDerivAt_id k)
    have hgLocal : (fun w => G (t,w)) =ᶠ[𝓝 k] fun w => (w-W t)*τ (t,w) := by
      exact (hLine.continuousAt.eventually (hUo.mem_nhds hIn)).mono (fun w hw => hUdata hw)
    have hτLocal : HasDerivAt (fun w => τ (t,w)) (h t) k :=
      (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt k hLine |>.differentiableAt.hasDerivAt
    have hP := ((hasDerivAt_id k).sub_const (W t)).mul hτLocal
    have hx := (hP.congr_of_eventuallyEq hgLocal).deriv
    simpa [q,d,add_comm] using hx
  have hD₀ : d 0 = 0 := by simp [d,hW₀]
  have h' : HasDerivAt d (-(deriv W 0)) 0 :=
    ((hW.differentiableAt (by simp)).hasDerivAt.const_sub k)
  have hh₀ : h 0 = 0 := ((hasDerivAt_const k (1:ℝ)).congr_of_eventuallyEq hτBase).deriv
  have hCont : ContinuousAt h 0 := by
    let K (p : ℝ × ℝ) := fderiv ℝ τ p (0,1)
    have hFun (t : ℝ) :
        HasDerivAt (fun w : ℝ => (t,w)) (0,1) k :=
      (hasDerivAt_const k t).prodMk (hasDerivAt_id k)
    have he : (fun t => K (t,k)) =ᶠ[𝓝 0] h := by
      filter_upwards [hNear] with t ht
      exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt k (hFun t)).deriv.symm
    have hK : ContinuousAt K (0,k) := (hτ.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    exact (hK.comp (f := fun t : ℝ => (t,k)) hTime).congr he
  have hProd : HasDerivAt (fun t => d t*h t) 0 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have he : slope (fun t => d t*h t) 0 = fun t => (slope d 0 t)*h t := by
      funext t
      simp [slope,hD₀,smul_eq_mul]
      ring
    rw [he]
    simpa [hh₀] using h'.tendsto_slope.mul (hCont.tendsto.mono_left nhdsWithin_le_nhds)
  have hSwap := swap_time_and_depth_derivatives (1:ℝ) hG
  have hSwapEq : fderiv ℝ (fun w => deriv (fun t => G (t,w)) 0) k 1 = rate := by
    rw [hMixed.hasFDerivAt.fderiv]
    simp
  rw [hSwapEq] at hSwap
  have hOut := hSwap.sub hProd
  convert hOut.congr_of_eventuallyEq ?_ using 1
  · ring
  · filter_upwards [hQual] with t ht
    change τ (t,k) = q t-d t*h t
    rw [ht]
    ring

private theorem actual_contact_gap_ratio_time_slope
    {rho k : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hGRoot : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1)
    (hτ₀ : τ (0,k) = 1) (hτ : ContDiffAt ℝ 1 τ (0,k))
    (hForm : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p) :
    HasDerivAt (fun t => τ (t,k)) k 0 := by
  have hxLine := (stationary_contact_germ hRoot hk hx₀ hx.continuousAt hStat).2
  let G (p : ℝ × ℝ) := (x p).2-(x p).1
  have hG : ContDiffAt ℝ 2 G (0,k) := hx.snd.sub hx.fst
  have hStatT := stationary_branch_time_jet hRoot hk hx₀ hx.continuousAt hStat
  have hMixed : HasDerivAt (fun w => deriv (fun t => G (t,w)) 0) k k := by
    let A (z : ℝ) := anchorScaleCoefficient z 1
    let b (z : ℝ) := leadingGap z 1
    let D := radialCoefficient rho rho 1
    let m := k^2*(7*A rho-rho*deriv A rho)+(2*b rho-rho*deriv b rho)/k^3
    have hE : HasDerivAt (fun w => -m/(2*D)+k*w) k k := by
      simpa using (((hasDerivAt_id k).const_mul k).const_add (-m/(2*D)))
    apply hE.congr_of_eventuallyEq
    filter_upwards [hStatT] with w hw
    have hf : HasDerivAt (fun t => (x (t,w)).1) (-k*w) 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hw
    have hs : HasDerivAt (fun t => (x (t,w)).2) (-m/(2*D)) 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hw
    have h : HasDerivAt (fun t => G (t,w)) (-m/(2*D)-(-k*w)) 0 := hs.sub hf
    rw [h.deriv]
    ring
  have hTauB : ∀ᶠ w in 𝓝 k, τ (0,w) = 1 := by
    have hLine : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝 k) (𝓝 (0,k)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hLine.eventually hForm,hxLine] with w hw hxw
    by_cases hwk : w = k
    · simpa [hwk] using hτ₀
    · have h := hw (by simpa [hW₀] using hwk)
      simpa [hW₀,hxw,div_self (sub_ne_zero.mpr hwk)] using h.symm
  have hEq : ∀ᶠ p in 𝓝 (0,k), G p = (p.2-W p.1)*τ p := by
    have hT : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (0,k)) (𝓝 0) :=
      continuousAt_fst
    filter_upwards [hForm,hT.eventually hGRoot] with p hp hq
    by_cases hn : p.2 = W p.1
    · rcases p with ⟨t,w⟩
      dsimp at hn hq
      subst w
      simp [G,hq]
    · simpa [G,mul_comm] using (div_eq_iff (sub_ne_zero.mpr hn)).mp (hp hn)
  exact smooth_quotient_time_slope hW₀ hW hG hτ hTauB hEq hMixed

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

theorem actual_cutoff_face_level_time_jet
    {rho k : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hτ : ContDiffAt ℝ 1 τ (0,k))
    (hMatch : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p) :
    let A := anchorScaleCoefficient rho 1
    let H := 5*A
    let D := radialCoefficient rho rho 1
    let α := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
    let u := D/(H+D)
    let a := H*D/(H+D)
    HasDerivAt (fun t => energyAverage rho ((t,k,x (t,k)),k-W t,(u,u-τ (t,k))))
      (7*k*a - (2*k*α-3*γ/k^4)*u*(1-u) + (4/3)*H*(deriv W 0)*u^3/k + 2*k*a) 0 := by
  intro A H D α γ u a
  have hx := (stationary_contact_germ hRoot hk hx₀ hx hStat).1
  obtain ⟨_,hA,_,hD,_,_,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hDen : H+D ≠ 0 := (add_pos hH hD).ne'
  have hGRoot := actual_cutoff_contact_root_of_ratio hW₀ hW.continuousAt
    (hx.of_le (by norm_num)) (hτ.of_le (by norm_num)) hMatch
  have hτ₀ := contact_ratio_at_zero hW₀ hτ.continuousAt
    (stationary_contact_germ hRoot hk hx₀ hx.continuousAt hStat).2 hMatch
  have hτT := actual_contact_gap_ratio_time_slope hRoot hk hW₀ hW hx₀ hx hStat
    hGRoot hτ₀ hτ hMatch
  let dir (t : ℝ) : ℝ × ℝ := (u,u-τ (t,k))
  have hDir₀ : dir 0 = (u,u-1) := by simp [dir,hτ₀]
  have hDir : HasDerivAt dir (0,-k) 0 :=
    (hasDerivAt_const 0 u).prodMk (hτT.const_sub u)
  have hGap : HasDerivAt (fun t => k-W t) (-(deriv W 0)) 0 :=
    (hW.differentiableAt (by simp)).hasDerivAt.const_sub k
  have h := actual_energy_chart_time_jet hRoot hk hx₀ hx.continuousAt hStat
    (show k-W 0 = 0 by simp [hW₀]) hGap hDir₀ hDir
  convert h using 1
  simp only
  have hu : a=H*u := by dsimp [a,u]; ring
  have hv : D*(1-u)=a := by
    dsimp [u,a]
    field_simp [hDen]
    ring
  have hQuad : H*u^2+D*(u-1)^2=a := by
    calc
      _ = (H*u)*u+(D*(1-u))*(1-u) := by ring
      _ = a := by rw [← hu,hv]; ring
  change _ = 7*k*H*u^2+(2*k*α-3*γ/k^4)*u*(u-1)+7*k*D*(u-1)^2-
    -(deriv W 0)*(4/3)*H*u^3/k+2*H*u*0+2*D*(u-1)*(-k)
  linear_combination (-7*k)*hQuad + (-2*k)*hv

end

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy
