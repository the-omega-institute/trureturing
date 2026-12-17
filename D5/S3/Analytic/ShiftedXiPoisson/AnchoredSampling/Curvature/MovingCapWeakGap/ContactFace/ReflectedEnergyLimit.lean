/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedEnergyLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedEnergyLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform reflected Hessian limits at the centered upper-face threshold scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedLocalGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit

noncomputable section

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit
open QuarticDepthInfima SignedDirectionGain
open MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactBranchJointGeometry
open MovingCapWeakGap.ContactBranchActiveRateGeometry MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactBranchSmallExcess MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactProfile
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
  (variable_depth_geometry)

open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.ContactCapCurvature
open MovingCapWeakGap.ContactFace.UpperFaceMinimum MovingCapWeakGap.ContactJointDirection
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold (near_weighted_center)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw (lineHessian_neg angleDirection_neg)

/-- The two reflected capped-Hessian energies converge uniformly on every bounded
rescaled box about the actual fixed-reference face minimizer. -/
theorem actual_reflected_face_limit :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let Energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (Energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
        ∃ y ∈ cappedUnitDirections, Energy (t,w) y = Q (t,w) ∧
          ∀ z ∈ cappedUnitDirections, Energy (t,w) z = Q (t,w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      ∀ B > 0, ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧
        ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          ∀ y ∈ cappedUnitDirections, Energy (t,w) y = Q (t,w) →
          let x := scaledDepth t y.1
          let d := w-W t
          let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
          let I := Icc (k-R) (k+R)
          ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
            (∀ r ∈ I, E r = E m → r = m) ∧
            ∀ u v b : ℝ, |u| ≤ B → |v| ≤ B → |b| ≤ B → 0 ≤ v →
              let r := m+t*d*u
              let z : ℝ × ℝ := (r,r+t^2*d*v)
              let α := Real.arcsin (t*(t*d*b))
              let qp := Energy (t,w) (depths (t,z),angleDirection y.2 α)
              let qn := Energy (t,w) (depths (t,z),angleDirection y.2 (Real.pi-α))
              let E₀ := Q (t,w)+t^2*E m
              let even := (H+D)*u^2-2*a*v+G*b^2
              let odd := 4*k*a*b
              depths (t,z) ∈ depthTriangle 1 ∧ |t*(t*d*b)| < 1 ∧
              |(qp-E₀)/(t^4*d^2)-(even-odd)| < ε ∧
                |(qn-E₀)/(t^4*d^2)-(even+odd)| < ε := by
  intro readH rho hRoot k H D a G Energy Q
  obtain ⟨hρ,_,_,hD,hk,_,hJac,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  have hJac' : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*(H/5)) (2*D) := by
    convert hJac using 2
    dsimp [H]
    ring
  obtain ⟨W,C,hW₀,_,hW,hC,hOpt,hGap⟩ := moving_cap_contact_face_rate (rho := rho) hRoot
  obtain ⟨U,R,M,T,hU₀,hU,hR,hM,hT,hUpper⟩ := moving_cap_upper_face_minimum (rho := rho) hRoot
  obtain ⟨s,_,_,hs₀,hs,_,_,_,_,hStat,_,_,_,hBranch⟩ := contact_branch_values (k := k) hRoot rfl
  obtain ⟨Ls,J,hJ,hLip⟩ := (hs.of_le (by norm_num)).exists_lipschitzOnWith
  let L := (4*M+1)*(1+(Ls : ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLL : (Ls : ℝ) ≤ L := by
    have h1 : 1 ≤ 4*M+1 := by linarith
    have h2 : 0 ≤ 1+(Ls : ℝ) := by positivity
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left h2 h1)
  have hBoth : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), 0 < p.1 → (p.2 ≤ U p.1 ↔ p.2 ≤ W p.1) := by
    filter_upwards [hOpt,Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) hT] with p hO hp ht
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht] at hp
    obtain ⟨y,hy,hyQ,hWy⟩ := hO ht
    obtain ⟨_,_,_,hUy⟩ := (hUpper p.1 p.2 ht hp.1 hp.2).1
    exact ((hUy y hy hyQ).2).symm.trans ((hWy y hy hyQ).2)
  have hUT : Tendsto U (𝓝[>] 0) (𝓝 k) := by
    rw [show k = U 0 from hU₀.symm]
    exact hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hWT : Tendsto W (𝓝[>] 0) (𝓝 k) := by
    rw [show k = W 0 from hW₀.symm]
    exact hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hSame := nearby_lower_cuts_eq hUT hWT hBoth
  have hSame₁ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → U t = W t := eventually_nhdsWithin_iff.mp hSame
  have hSame₂ := continuous_fst.continuousAt (x := ((0,k) : ℝ × ℝ)) |>.eventually hSame₁
  obtain ⟨T₁,hT₁,hClass⟩ := Metric.eventually_nhds_iff_ball.mp hOpt
  refine ⟨W,R,min T T₁,hW₀,hW,hR,lt_min hT hT₁,?_,?_⟩
  · intro t w ht ht' hw
    apply hClass (t,w) _ ht
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact ⟨ht'.trans_le (min_le_right _ _), hw.trans_le (min_le_right _ _)⟩
  intro B hB ε hε
  obtain ⟨δ,hδ,hLocal⟩ :=
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedLocalGeometry.rescaled_reflected_limit_local (H := H) (D := D) (A := M+2)
    (L := L) (J := M+H/(H+D)*C) hRoot hρ hk hD rfl hJac'
    hL (by positivity) (by positivity) hB ε hε
  let e (p : ℝ × ℝ) := |p.1|+|p.2-k|
  have heC : Continuous e := by unfold e; fun_prop
  let bound := min δ (min (min T T₁) (min 1 (1/(2*(C+1)))))
  have hbound : 0 < bound := by dsimp [bound]; positivity
  have heSmall : ∀ᶠ p in 𝓝 (0,k), e p < bound := by
    apply heC.continuousAt.eventually_lt continuousAt_const
    simpa [e] using hbound
  let gap (p : ℝ × ℝ) := p.2-W p.1
  have hgC : ContinuousAt gap (0,k) :=
    continuous_snd.continuousAt.sub (hW.continuousAt.comp_of_eq continuous_fst.continuousAt rfl)
  have hgSmall : ∀ᶠ p in 𝓝 (0,k), gap p < 1 := by
    apply hgC.eventually_lt continuousAt_const
    change k-W 0 < 1
    rw [show W 0 = k from hW₀,sub_self]
    norm_num
  have hCapping := capAt_admissible (k := k) hρ
  let ref (p : ℝ × ℝ) : Param := (p.1,p.2,s p)
  have hRefGeom : ContinuousAt ref (0,k) :=
    continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.prodMk hs.continuousAt)
  have hRefAt : ref (0,k) = (0,k,(k,k)) := by simp [ref,hs₀]
  have hTend : Tendsto ref (𝓝 (0,k)) (𝓝 (0,k,(k,k))) := hRefAt ▸ hRefGeom.tendsto
  have hGeo : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), 0 < (s p).1 ∧ 0 < capSep rho (p.1,p.2,s p) := by
    exact (hTend.eventually (variable_depth_geometry (k := k) hρ hk)).mono
      (fun p hp => ⟨hp.1,hp.2.2⟩)
  have hJ' : ∀ᶠ p in 𝓝 (0,k), p ∈ J := hJ
  have hInputs := hGap.and (hOpt.and (hSame₂.and (heSmall.and (hgSmall.and
    (hStat.and (hBranch.and (hJ'.and (hCapping.and hGeo))))))))
  obtain ⟨δ',hδ',hIn⟩ := Metric.eventually_nhds_iff_ball.mp hInputs
  refine ⟨min δ' (min T T₁),lt_min hδ' (lt_min hT hT₁),min_le_right _ _,?_⟩
  intro t w ht ht' hw hwW y hy hyQ x d E I
  let p : ℝ × ℝ := (t,w)
  have hp : p ∈ Metric.ball (0,k) δ' := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact ⟨ht'.trans_le (min_le_left _ _), hw.trans_le (min_le_left _ _)⟩
  obtain ⟨hpGap,hpOpt,hpSame,hpSmall,hpDS,hpStat,hpBranch,hpJ,hpCap,hpGeo⟩ := hIn p hp
  have hd : 0 < d := sub_pos.mpr hwW
  have eEq : e p = t+|w-k| := by dsimp [e,p]; rw [abs_of_pos ht]
  have htT : t < T := ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwT : |w-k| < T := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hUR : U t < w := by rw [hpSame ht]; exact hwW
  obtain ⟨m,hm,hMin,hUnique,hMpos,_⟩ := (hUpper t w ht htT hwT).2 y hy hyQ hUR
  rw [hpSame ht] at hMpos
  refine ⟨m,hm,hMin,hUnique,?_⟩
  obtain ⟨_,_,_,hCut⟩ := hpOpt ht
  have hNF : y.1.2 ≠ 1 := fun h => hwW.not_ge ((hCut y hy hyQ).2.mp h)
  obtain ⟨_,_,_,hAt⟩ := hpBranch ht
  obtain ⟨hc,hxE,hQeval⟩ := hAt y hy hyQ
  rw [ite_eq_right (mt hc.mpr hNF)] at hxE hQeval
  have hGrad : movingGradient rho (p,x) = 0 := by rwa [show x = s p from hxE]
  have hd1 : d ≤ 1 := hpDS.le
  have hGap' : |x.2-x.1-d| ≤ C*(t+|w-k|)*d := by
    simpa only [x,d,p,max_eq_right hd.le] using hpGap ht y hy hyQ
  have he1 : t+|w-k| ≤ 1 := by
    rw [← eEq]
    exact hpSmall.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCe : C*(t+|w-k|) ≤ 1/2 := by
    rw [← eEq]
    have hc := hpSmall.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    change e p ≤ 1/(2*(C+1)) at hc
    have h := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp hc
    nlinarith only [h,show 0 ≤ e p by dsimp [e]; positivity]
  have hPnorm : ‖p-(0,k)‖ ≤ t+|w-k| := by
    change max |t-0| |w-k| ≤ _
    rw [sub_zero,abs_of_pos ht]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left ht.le)
  have hxRate : ‖x-(k,k)‖ ≤ (Ls : ℝ)*(t+|w-k|) := by
    have h := hLip.dist_le_mul p hpJ (0,k) (mem_of_mem_nhds hJ)
    rw [dist_eq_norm,dist_eq_norm,hs₀,← hxE] at h
    exact h.trans (mul_le_mul_of_nonneg_left hPnorm Ls.coe_nonneg)
  obtain ⟨hmNear,hmA,hmJ⟩ := near_weighted_center hH hD hd he1 hM hCe hGap' hMpos
  have hmRate : |m-k| ≤ L*(t+|w-k|) := by
    refine hmNear.trans ((mul_le_mul_of_nonneg_left hxRate (by positivity)).trans ?_)
    dsimp [L]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (show (Ls : ℝ) ≤ 1+(Ls : ℝ) from le_add_of_nonneg_left zero_le_one)
      (show 0 ≤ 4*M+1 by positivity)
  have hxRate' := hxRate.trans (mul_le_mul_of_nonneg_right hLL (by positivity : 0 ≤ t+|w-k|))
  have hDepth : depths (t,x) = y.1 := scaledDepth_inverse ht.ne' y.1
  have hxDep : depths (t,x) ∈ depthTriangle 1 := hDepth ▸ hy.1
  have hMinLoc : IsLocalMin E m := hMin.isLocalMin (Icc_mem_nhds hm.1 hm.2)
  have heS : t+|w-k| < δ := eEq ▸ hpSmall.trans_le (min_le_left _ _)
  intro u v b hu hv hb hv₀ r z α qp qn Base even odd
  let dir := movingJointDirection rho (capAt rho p) w (t,x)
  have hxS : x = s p := hxE
  have hxRight : 0 < x.1 := by rw [hxS]; exact hpGeo.1
  have hxSep : 0 < capSep rho (t,w,x) := by rw [hxS]; exact hpGeo.2
  obtain ⟨_,hRefV,hRefMin⟩ := reduced_moving_exact hpCap.1 ht hpCap.2 hρ.2
    (div_mul_cancel₀ _ hpCap.2.ne') hRoot hxRight hxDep hxSep
  let value (v : ℝ × ℝ) := diagonalCurvature (capAt rho p) (1-t*w) +
    t^2*movingJointProfile rho (t,w,v)
  have hRefV' : Energy p (depths (t,x),dir) = value x := hRefV
  have hDirV : Energy p (depths (t,x),dir) = Q p :=
    hRefV'.trans ((congrArg value (show x = s p from hxE)).trans hQeval.symm)
  have hY : y.2 = dir ∨ y.2 = -dir := by
    apply (hRefMin y.2 hy.2).2.mp
    change Energy p (depths (t,x),y.2) = _
    rw [hDepth,hyQ,← hDirV]
    exact hRefV
  obtain ⟨hzDep,hArg,hPlus,hMinus⟩ := hLocal t w x m d ht heS hd hd1 hpCap.1 hpCap.2 hxDep
    hGrad hMinLoc hxRate' hmRate hmA hmJ u v b hu hv hb hv₀
  have hRead (θ : ℝ) : Energy p (depths (t,z),angleDirection y.2 θ) =
      Energy p (depths (t,z),angleDirection dir θ) := by
    rcases hY with hY|hY
    · rw [hY]
    · rw [hY,angleDirection_neg]
      exact lineHessian_neg _ _ _
  have scale (e₁ : ℝ) :
      ((e₁-Q p)/t^2-E m)/(t^2*d^2) = (e₁-Base)/(t^4*d^2) := by
    dsimp [Base,p]
    field_simp [ht.ne',hd.ne']
    ring
  change |((Energy p (depths (t,z),angleDirection dir α)-
    Energy p (depths (t,x),dir))/t^2-E m)/(t^2*d^2)-
      ((H+D)*u^2-2*D*(H/(H+D))*v+G*b^2-4*D*k*(H/(H+D))*b)| < ε at hPlus
  change |((Energy p (depths (t,z),angleDirection dir (Real.pi-α))-
    Energy p (depths (t,x),dir))/t^2-E m)/(t^2*d^2)-
      ((H+D)*u^2-2*D*(H/(H+D))*v+G*b^2+4*D*k*(H/(H+D))*b)| < ε at hMinus
  rw [hDirV,scale,← hRead] at hPlus hMinus
  have hEven : (H+D)*u^2-2*D*(H/(H+D))*v+G*b^2 = even := by dsimp [even,a]; ring
  have hOdd : 4*D*k*(H/(H+D))*b = odd := by dsimp [odd,a]; ring
  rw [hEven,hOdd] at hPlus hMinus
  exact ⟨hzDep,hArg,hPlus,hMinus⟩



end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit
