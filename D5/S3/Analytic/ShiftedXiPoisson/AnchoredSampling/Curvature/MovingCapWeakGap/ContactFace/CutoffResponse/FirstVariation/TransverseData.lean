/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseData
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseData
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Zero-scale derivatives of the actual cutoff face and polar density. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData

noncomputable section

set_option maxHeartbeats 2500000

open Set Filter Real MeasureTheory
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactDeficit
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchSmallExcess
open MovingCapWeakGap.ContactBranchVariableGeometry MovingCapWeakGap.ContactBranchJointGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
open private zero_scale_normalized_energy_rational_extension from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open private mixed_average_at_contact from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open private mixed_at_zero separation_at_zero from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement

private theorem transverse_cutoff_energy_jet {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0)
    (hBalance : 2 * anchorScaleCoefficient rho 1 * k^5 = 3 * leadingGap rho 1)
    (hStat : ∀ᶠ w in 𝓝 k, movingGradient rho ((0,w),(k,w)) = 0)
    (q : ℝ × ℝ) :
    HasDerivAt (fun w => energyAverage rho ((0,w,k,w),w-k,q))
      (-(20/3)*anchorScaleCoefficient rho 1*q.1^3/k) k := by
  let j (w : ℝ) : ChartParameter := ((0,w,k,w),w-k,q)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let z (w : ℝ) := (w-k)*q.1/k
  let rat (w : ℝ) := A*q.1^2*(3*(z w)^3+15*(z w)^2+25*z w+15)/(3*(1+z w)^3)+D*q.2^2
  have hj : ContinuousAt j k := by unfold j; fun_prop
  have hj₀ : j k = ((0,k,k,k),0,q) := by simp [j]
  have hEnergy : ContinuousAt (energyAverage rho ∘ j) k :=
    (actual_energy_has_smooth_hessian_average hRho hk q).continuousAt.comp_of_eq hj hj₀
  have hz : HasDerivAt z (q.1/k) k := by
    have h := (((hasDerivAt_id k).sub_const k).mul_const q.1).div_const k
    simpa [z] using h
  have hz₀ : z k = 0 := by simp [z]
  have hDen : 3*(1+z k)^3 ≠ 0 := by simp [hz₀]
  have hRat : HasDerivAt rat (-(20/3)*A*q.1^3/k) k := by
    have hN := ((((hz.pow 3).const_mul 3).add ((hz.pow 2).const_mul 15)).add
      (hz.const_mul 25)).add_const 15
    have h := ((((hN.const_mul (A*q.1^2)).div
      (((hz.const_add 1).pow 3).const_mul 3) hDen)).add_const (D*q.2^2))
    convert h using 1
    simp only [Pi.pow_apply, Pi.add_apply, hz₀]
    norm_num
    ring
  have hj' := hj.tendsto.eventually (by
    rw [hj₀]
    exact full_chart_quotients_match_averages hRho hk q)
  have hs : ∀ᶠ w : ℝ in 𝓝 k, k+(w-k)*q.1 ≠ 0 := by
    exact (show Continuous (fun w : ℝ => k+(w-k)*q.1) by fun_prop).continuousAt.eventually_ne
      (by simpa using hk)
  have hEq : energyAverage rho ∘ j =ᶠ[𝓝[≠] k] rat := by
    filter_upwards [hj'.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds,
      hStat.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hq hs hw hne
    have hd : w-k ≠ 0 := sub_ne_zero.mpr hne
    exact ((hq hd hw).1).symm.trans
      (zero_scale_normalized_energy_rational_extension hRho hk hd hs hBalance)
  have hAt : energyAverage rho (j k) = rat k :=
    tendsto_nhds_unique hEnergy.continuousWithinAt
      (hRat.continuousAt.continuousWithinAt.congr' hEq.symm)
  apply hRat.congr_of_eventuallyEq
  filter_upwards [eventually_nhdsWithin_iff.mp hEq] with w hw
  by_cases he : w = k
  · subst w
    exact hAt
  · exact hw he

private theorem zero_scale_rotation_data {rho k w : ℝ} {u : ℝ × ℝ}
    (hr : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    let G := jointSeparation rho (0,k,k)
    let B := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    capRotationSeparation rho (0,w,(k,w),u) = G ∧
      capRotationMixed rho (0,w,(k,w),u) = B*u.1*(u.2-w) := by
  intro G B
  obtain ⟨_,_,hG,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hr hk
  have hg : 0 < G := by simpa [G,movingCap] using hG
  have href : capSep rho (0,w,k,w) = G := separation_at_zero hr.2
  have hsample : capSep rho (0,w,u.1,u.2) = G := separation_at_zero hr.2
  have hmix : capMix rho (0,w,k,w) = 0 := by
    change movingJointMixed rho (movingCap rho (0,w,k,w)) w (0,k,w) = 0
    rw [mixed_at_zero,sub_self]
    ring
  have hgRef : axisGap rho (0,w,k,w) = G := by simp [axisGap, href]
  have hlen : axisLength rho (0,w,k,w) = G := by
    simp [axisLength, hgRef, sqrt_sq hg.le]
  have hm : axisScaledMean rho (0,w,k,w) = 0 := by simp [axisScaledMean, hmix]
  have hv : axisGapCoord rho (0,w,k,w) = 1 := by simp [axisGapCoord, hgRef, hlen,hg.ne']
  constructor
  · change rotatedSeparation rho w (0,(k,w),u) = G
    simp [rotatedSeparation, hv, hsample]
  · change scaledRotatedMixed rho w (0,(k,w),u) = B*u.1*(u.2-w)
    simp only [scaledRotatedMixed,hm,hv,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      one_pow,zero_sub,zero_add,mul_neg,mul_one]
    change -(movingJointMixed rho (movingCap rho (0,w,u.1,u.2)) w (0,u.1,u.2)) = _
    rw [mixed_at_zero]
    unfold B
    ring

private theorem transverse_cutoff_mixed_germ {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0)
    (hStat : ∀ᶠ w in 𝓝 k, movingGradient rho ((0,w),(k,w)) = 0)
    (q₀ : ℝ × ℝ) :
    let B := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (k,q₀),
      mixedAverage rho ((0,p.1,k,p.1),p.1-k,p.2) = B*(k+(p.1-k)*p.2.1)*p.2.2 := by
  intro B
  let j (p : ℝ × (ℝ × ℝ)) : ChartParameter := ((0,p.1,k,p.1),p.1-k,p.2)
  let m (p : ℝ × (ℝ × ℝ)) := B*(k+(p.1-k)*p.2.1)*p.2.2
  have hj : Continuous j := by unfold j; fun_prop
  have hj₀ : j (k,q₀) = ((0,k,k,k),0,q₀) := by simp [j]
  have hj' := hj.continuousAt.tendsto.eventually (by
    rw [hj₀]
    exact full_chart_quotients_match_averages hRho hk q₀)
  have hp : Tendsto (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (𝓝 (k,q₀)) (𝓝 k) :=
    continuous_fst.continuousAt
  have hpunc : ∀ᶠ p in 𝓝 (k,q₀), p.1 ≠ k → mixedAverage rho (j p) = m p := by
    filter_upwards [hj',hp.eventually hStat] with p hq hw
    intro hne
    have hd : p.1-k ≠ 0 := sub_ne_zero.mpr hne
    rw [show mixedAverage rho (j p) =
        scaledRotatedMixed rho p.1 (0,(k,p.1),(k,p.1)+(p.1-k) • p.2)/(p.1-k) from ((hq hd hw).2).symm]
    rw [show scaledRotatedMixed rho p.1 (0,(k,p.1),(k,p.1)+(p.1-k) • p.2) =
        B*((k,p.1)+(p.1-k) • p.2).1*(((k,p.1)+(p.1-k) • p.2).2-p.1) from
      (zero_scale_rotation_data (w := p.1) (u := (k,p.1)+(p.1-k) • p.2) hRho hk).2]
    simp only [m,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp [hd]
    ring
  filter_upwards [hpunc] with p hp
  by_cases he : p.1 = k
  · change mixedAverage rho (j p) = m p
    rw [show j p = ((0,k,k,k),0,p.2) by simp [j,he], mixed_average_at_contact hRoot hkDef]
    have hCoeff := radial_mixed_identity hRoot hRho
    dsimp [m,B]
    rw [he,sub_self,zero_mul,add_zero]
    have hCoeff' : -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) = 2*radialCoefficient rho rho 1 := by
      convert hCoeff using 1 <;> ring
    exact congrArg (fun b : ℝ => b * k * p.2.2) hCoeff'.symm
  · exact hp he

private theorem cutoff_radial_root_directional_derivative
    {F : ℝ × ℝ → ℝ} {p₀ a S : ℝ}
    (ha : 0 < a) (hS : √a < S) (hF : ContDiffAt ℝ 1 F (p₀,√a))
    (hCont : ∀ r ∈ Icc (√a/2) S, ContinuousAt F (p₀,r))
    (hBase : ∀ r : ℝ, F (p₀,r) = r^2-a) :
    let R (p : ℝ) := sSup {r ∈ Icc (√a/2) S | F (p,r) = 0}
    R p₀ = √a ∧
      HasDerivAt R (-(fderiv ℝ F (p₀,√a) (1,0))/(2*√a)) p₀ := by
  intro R
  have hR0 := sqrt_pos.mpr ha
  have hRa := sq_sqrt ha.le
  have hSlope := smooth_radial_derivative_of_base_quadratic (hF.differentiableAt (by simp)) hBase
  have hZero (r : ℝ) (hr : r ∈ Icc (√a/2) S) : F (p₀,r) = 0 ↔ r = √a := by
    rw [hBase, sub_eq_zero]
    constructor
    · intro he
      have hp : (r-√a)*(r+√a) = 0 := by nlinarith only [he,hRa]
      have hrn : 0 ≤ r := (by positivity : 0 ≤ √a/2).trans hr.1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (add_pos_of_nonneg_of_pos hrn hR0).ne')
    · rintro rfl
      exact hRa
  obtain ⟨hR,hRdiff,hRloc⟩ := smooth_unique_radial_root
    (show √a ∈ Ioo (√a/2) S from ⟨half_lt_self hR0,hS⟩) hF (by rw [hSlope]; positivity) hCont hZero
  change R p₀ = √a at hR
  have hDeriv : HasDerivAt R (deriv R p₀) p₀ := hRdiff.differentiableAt (by simp) |>.hasDerivAt
  have hParam : HasDerivAt (fun p => (p,R p)) (1,deriv R p₀) p₀ :=
    (hasDerivAt_id p₀).prodMk hDeriv
  have hCompose := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq p₀ hParam (by simp [hR])
  have hCompZero : HasDerivAt (fun p => F (p,R p)) 0 p₀ :=
    (hasDerivAt_const p₀ (0:ℝ)).congr_of_eventuallyEq (hRloc.mono (fun _ h => h.2.1))
  have hEq := hCompose.unique hCompZero
  change fderiv ℝ F (p₀,√a) (1,deriv R p₀) = 0 at hEq
  have hDecomp : (1,deriv R p₀) = ((1,0) : ℝ × ℝ) + (deriv R p₀) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hDecomp,map_add,map_smul,hSlope,smul_eq_mul] at hEq
  refine ⟨hR,?_⟩
  convert hDeriv using 1
  rw [div_eq_iff (by positivity : 2*√a ≠ 0)]
  linarith only [hEq]

private theorem transverse_density_jet
    {R : ℝ → ℝ} {k r r' u theta J G gamma beta : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hk : 0 < k) (hgamma : 0 < gamma)
    (hR : R k = r)
    (hDiff : HasDerivAt R r' k) :
    HasDerivAt
      (fun w => |gamma*(k+(w-k)*beta*(R w*u))*R w*u*sin theta| * (4*(R w)^2*u/(J*G)))
      (4*gamma*u^2*|sin theta|/(J*G)*(3*k*r^2*r'+beta*r^4*u)) k := by
  have hPos : ∀ᶠ w in nhds k, 0 < gamma*(k+(w-k)*beta*(R w*u))*R w*u := by
    have h := hDiff.continuousAt
    have hCont : ContinuousAt (fun w => gamma*(k+(w-k)*beta*(R w*u))*R w*u) k := by
      fun_prop (disch := assumption)
    have hAt : 0 < gamma*(k+(k-k)*beta*(R k*u))*R k*u := by
      rw [hR]
      simp only [sub_self,zero_mul,add_zero]
      positivity
    exact hCont.eventually (isOpen_Ioi.mem_nhds hAt)
  have hs : HasDerivAt (fun w => k+(w-k)*beta*(R w*u)) (beta*(r*u)) k := by
    have h := (((((hasDerivAt_id k).sub_const k).mul_const beta).mul
      (hDiff.mul_const u)).const_add k)
    simpa [hR] using h
  have h :=
    (((hs.mul (hDiff.pow 3)).const_mul (4*gamma*u^2*|sin theta|/(J*G))))
  have h' : HasDerivAt
      (fun w => (4*gamma*u^2*|sin theta|/(J*G))*( (k+(w-k)*beta*(R w*u))*(R w)^3))
      (4*gamma*u^2*|sin theta|/(J*G)*(3*k*r^2*r'+beta*r^4*u)) k := by
    convert h using 1
    simp [hR, Pi.pow_apply]
    left
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [hPos] with w hw
  rw [abs_mul, abs_of_pos hw]
  ring

theorem transverse_face_level_jet
    {rho k : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k)
    (hx : ∀ᶠ w in 𝓝 k, x (0,w) = (k,w))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hτ₀ : τ (0,k) = 1)
    (hτ : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let u := D/(H+D)
    HasDerivAt
      (fun w => energyAverage rho ((0,w,x (0,w)),w-W 0,(u,u-τ (0,w))))
      (-(4/3)*H*u^3/k) k := by
  intro H D u
  have hline : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝 k) (𝓝 (0,k)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have hτLine : ∀ᶠ w in 𝓝 k, τ (0,w) = 1 := by
    filter_upwards [hx,hline.eventually hτ] with w hw ht
    by_cases h : w = k
    · simpa [h] using hτ₀
    · have h' := ht (by simpa [hW₀] using h)
      simpa [hw,hW₀,div_self (sub_ne_zero.mpr h)] using h'.symm
  have hgrad : ∀ᶠ w in 𝓝 k, movingGradient rho ((0,w),(k,w)) = 0 := by
    filter_upwards [hx,hline.eventually hStat] with w hw ht
    simpa only [hw] using ht
  obtain ⟨hRho,_,_,_,hk₀,hBalance,_⟩ := moving_stationary_branch hRoot hk
  have hder := transverse_cutoff_energy_jet hRho hk₀.ne' hBalance (q := (u,u-1)) hgrad
  have hCoeff : -(20/3)*anchorScaleCoefficient rho 1*u^3/k = -(4/3)*H*u^3/k := by
    dsimp [H]
    ring
  rw [hCoeff] at hder
  apply hder.congr_of_eventuallyEq
  filter_upwards [hx,hτLine] with w hxw ht
  simp [hxw,ht,hW₀]

private theorem actual_transverse_root_jet
    {rho k S b' : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k)
    (hx : ∀ᶠ w in 𝓝 k, x (0,w) = (k,w))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) (theta : ℝ) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    √a < S →
    let b (w : ℝ) := a+b'*(w-k)
    let E (p : ℝ × ℝ) :=
      energyAverage rho (polarChart (H := H) (D := D) W x ((((0,p.1),b p.1),theta,0),p.2))
    let F (p : ℝ × ℝ) := E p - b p.1
    let R (w : ℝ) := sSup {r ∈ Icc (√a/2) S | F (w,r) = 0}
    R k = √a ∧ HasDerivAt R
      ((b'+ (4/3)*H*(√a*cos theta/√H)^3/k)/(2*√a)) k := by
  intro H D a hS b E F R
  obtain ⟨hRho,hA,_,hD,hk₀,hBalance,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  let q (r : ℝ) := (r*cos theta/√H,r*sin theta/√D)
  let j (p : ℝ × ℝ) : ChartParameter := ((0,p.1,k,p.1),p.1-k,q p.2)
  have hj (r : ℝ) : ContDiffAt ℝ 1 j (k,r) := by unfold j q; fun_prop
  have hJ₀ (r : ℝ) : j (k,r) = ((0,k,k,k),0,q r) := by simp [j]
  have hChart (r : ℝ) : E =ᶠ[𝓝 (k,r)] (energyAverage rho) ∘ j := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hx] with p hp
    change x (0,p.1) = (k,p.1) at hp
    simp [E,polarChart,hW₀,hp,j,q]
  have hE (r : ℝ) : ContDiffAt ℝ 1 E (k,r) := by
    apply ContDiffAt.congr_of_eventuallyEq _ (hChart r)
    exact ((show ContDiffAt ℝ 1 (energyAverage rho) (j (k,r)) from by
      rw [hJ₀]
      exact actual_energy_has_smooth_hessian_average hRho hk₀.ne' (q r)).comp (k,r) (hj r))
  have hb (r : ℝ) : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => b p.1) (k,r) := by unfold b; fun_prop
  have hF (r : ℝ) : ContDiffAt ℝ 1 F (k,r) := (hE r).sub (hb r)
  have hBase (r : ℝ) : F (k,r) = r^2-a := by
    have hBaseEq := (hChart r).self_of_nhds
    rw [show F (k,r) = E (k,r) - b k from rfl, hBaseEq]
    change energyAverage rho (j (k,r)) - b k = _
    rw [hJ₀,energy_average_at_contact hRoot hk]
    have hEllipse := D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell.ellipse_value_via_ellipse hH hD r theta
    have he : H*(q r).1^2+D*(q r).2^2 = r^2 := hEllipse
    have hb₀ : b k = a := by simp [b]
    rw [hb₀]
    exact congrArg (fun u : ℝ => u-a) he
  have hline : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝 k) (𝓝 (0,k)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hgrad : ∀ᶠ w in 𝓝 k, movingGradient rho ((0,w),(k,w)) = 0 := by
    filter_upwards [hx,hline.eventually hStat] with w hw ht
    simpa only [hw] using ht
  have hlineR : HasDerivAt (fun w : ℝ => (w,√a)) (1,0) k :=
    (hasDerivAt_id k).prodMk (hasDerivAt_const k (√a))
  have hFE (r : ℝ) :
      HasDerivAt (fun w => E (w,r)) (-(20/3)*anchorScaleCoefficient rho 1*(q r).1^3/k) k := by
    apply (transverse_cutoff_energy_jet hRho hk₀.ne' hBalance hgrad (q r)).congr_of_eventuallyEq
    have ht : Tendsto (fun w : ℝ => (w,r)) (𝓝 k) (𝓝 (k,r)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (hChart r)] with w hw
    exact hw
  have hLevel : HasDerivAt b b' k := by
    simpa [b] using ((((hasDerivAt_id k).sub_const k).const_mul b').const_add a)
  have hDval :
      fderiv ℝ F (k,√a) (1,0) = -(20/3)*anchorScaleCoefficient rho 1*(q (√a)).1^3/k-b' :=
    (((hF (√a)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq k hlineR rfl).unique
      ((hFE (√a)).sub hLevel)
  obtain ⟨hValue,hDeriv⟩ := cutoff_radial_root_directional_derivative ha hS (hF (√a))
    (fun r _ => (hF r).continuousAt) hBase
  refine ⟨hValue,?_⟩
  rw [hDval] at hDeriv
  convert hDeriv using 1
  dsimp [H,q]
  ring

theorem actual_transverse_density_jet
    {rho k S b' : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k)
    (hx : ∀ᶠ w in 𝓝 k, x (0,w) = (k,w))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (theta : ℝ) {u : ℝ} (hu : 0 < u) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0,k,k)
    let a := H*D/(H+D)
    √a < S →
    let b (w : ℝ) := a+b'*(w-k)
    let C (w r : ℝ) := polarChart (H := H) (D := D) W x ((((0,w),b w),theta,0),r)
    let R (w : ℝ) := sSup {r ∈ Icc (√a/2) S | energyAverage rho (C w r) - b w = 0}
    let c (w : ℝ) := mixedAverage rho (C w (R w*u))
    let g (w : ℝ) := capRotationSeparation rho (sampleSegment (C w (R w*u),1))
    let R' := (b'+ (4/3)*H*(√a*cos theta/√H)^3/k)/(2*√a)
    HasDerivAt (fun w => |c w| * (4*(R w)^2*u/(√H*√D*|g w|)))
      (4*(2*D/√D)*u^2*|sin theta|/(√H*√D*G)*
        (3*k*(√a)^2*R'+(cos theta/√H)*(√a)^4*u)) k := by
  intro H D G a hS b C R c g R'
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hline : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝 k) (𝓝 (0,k)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hgrad : ∀ᶠ w in 𝓝 k, movingGradient rho ((0,w),(k,w)) = 0 := by
    filter_upwards [hx,hline.eventually hStat] with w hw ht
    simpa only [hw] using ht
  have hjet : R k = √a ∧ HasDerivAt R R' k :=
    actual_transverse_root_jet (b' := b') hRoot hk hW₀ hx hStat theta hS
  let q (w : ℝ) : ℝ × ℝ := (R w*u*cos theta/√H,R w*u*sin theta/√D)
  have hqCont : ContinuousAt q k := by
    have hR := hjet.2.continuousAt
    unfold q
    fun_prop (disch := assumption)
  have hChart : ∀ᶠ w in 𝓝 k, C w (R w*u) = ((0,w,k,w),w-k,q w) := by
    filter_upwards [hx] with w hw
    simp [C,polarChart,hW₀,hw,q]
  have hSamp (w : ℝ) :
      sampleSegment (((0,w,k,w),w-k,q w),1) = (0,w,(k,w),(k,w)+(w-k) • q w) := by
    simp [sampleSegment,sampleBase,MovingCapWeakGap.ContactFace.UpperFaceMinimum.sampleInclusion]
  let B := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
  have hCoeff := MovingCapWeakGap.ContactBranchSmallExcess.radial_mixed_identity hRoot hRho
  have hB : B = 2*D := by
    unfold B D
    convert hCoeff using 1
    ring
  have hEqG : ∀ᶠ w in 𝓝 k, g w = G := by
    filter_upwards [hChart] with w hw
    change capRotationSeparation rho (sampleSegment (C w (R w*u),1)) = G
    rw [hw,hSamp]
    exact (zero_scale_rotation_data (u := (k,w)+(w-k) • q w) hRho hk₀.ne').1
  have hEqC : ∀ᶠ w in 𝓝 k,
      c w = (2*D/√D)*(k+(w-k)*(cos theta/√H)*(R w*u))*R w*u*sin theta := by
    have hcGerm := transverse_cutoff_mixed_germ hRoot hk hRho hk₀.ne' hgrad (q k)
    have hpair := (tendsto_id (x := 𝓝 k)).prodMk_nhds hqCont.tendsto
    filter_upwards [hChart,hpair.eventually hcGerm] with w hw hc
    change mixedAverage rho (C w (R w*u)) = _
    rw [hw]
    change mixedAverage rho ((0,w,k,w),w-k,q w) = B*(k+(w-k)*(q w).1)*(q w).2 at hc
    rw [hc,hB]
    dsimp [q]
    ring
  have hDeriv := transverse_density_jet (R := R) (theta := theta) (J := √H*√D) (G := G)
    (beta := cos theta/√H) (gamma := 2*D/√D) (sqrt_pos.mpr ha) hu hk₀ (by positivity) hjet.1 hjet.2
  apply hDeriv.congr_of_eventuallyEq
  filter_upwards [hEqG,hEqC] with w hg hc
  rw [hc,hg,abs_of_pos hG]

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData
