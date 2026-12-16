/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ActualBoxVolumeRate
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ActualBoxVolumeRate
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform volume error on prescribed feasible reflected Hessian boxes. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedLocalGeometry

open Set Filter
open scoped Topology

private theorem uniform_two_point_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {o : E}
    (hf : ContDiffAt ℝ 2 f o) :
    ∃ L ≥ (0 : ℝ), ∃ R > 0, ∀ x y : E, ∀ r ∈ Ioo 0 R,
      x ∈ Metric.ball o r → y ∈ Metric.ball o r →
      ‖f y - f x - fderiv ℝ f o (y-x)‖ ≤ L*r*‖y-x‖ := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) o := hf.fderiv_right (by norm_num)
  obtain ⟨L,S,hS,hLip⟩ := hd.exists_lipschitzOnWith
  have hDiff : ∀ᶠ p in 𝓝 o, DifferentiableAt ℝ f p :=
    (hf.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt (by norm_num))
  have hEvent : ∀ᶠ p in 𝓝 o, p ∈ S ∧ DifferentiableAt ℝ f p :=
    Filter.Eventually.and hS hDiff
  obtain ⟨R,hR,hRball⟩ := Metric.eventually_nhds_iff_ball.mp hEvent
  refine ⟨(L : ℝ),L.coe_nonneg,R,hR,?_⟩
  intro x y r hr hx hy
  let g (p : E) := f p-fderiv ℝ f o p
  have hGD (p : E) (hp : p ∈ Metric.ball o r) :
      HasFDerivAt g (fderiv ℝ f p - fderiv ℝ f o) p := by
    have hp' := Metric.ball_subset_ball hr.2.le hp
    exact (hRball p hp').2.hasFDerivAt.sub (fderiv ℝ f o).hasFDerivAt
  have hNorm (p : E) (hp : p ∈ Metric.ball o r) : ‖fderiv ℝ g p‖ ≤ (L : ℝ)*r := by
    rw [(hGD p hp).fderiv]
    have hp' := Metric.ball_subset_ball hr.2.le hp
    have h := hLip.dist_le_mul p (hRball p hp').1 o (mem_of_mem_nhds hS)
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hp).le L.coe_nonneg)
  have h := (convex_ball o r).norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (hGD p hp).differentiableAt) hNorm hx hy
  calc
    _ = ‖g y - g x‖ := by
      congr 1
      dsimp [g]
      rw [map_sub]
      ring
    _ ≤ _ := h

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry

private theorem cap_rotation_sample_difference_rate {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let c := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ L ≥ 0, ∃ R > 0, ∀ r ∈ Ioo 0 R, ∀ (t w : ℝ) (ref z : ℝ × ℝ),
      (t,w,ref,ref) ∈ Metric.ball o r → (t,w,ref,z) ∈ Metric.ball o r →
      ∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, z-ref = s • u →
        |(capRotationMixed rho (t,w,ref,z) - capRotationMixed rho (t,w,ref,ref))/s
            - k*c*u.2| ≤ L*r*‖u‖ := by
  intro c o
  obtain ⟨L,hL,R,hR,h⟩ := uniform_two_point_error
    ((cap_rotation_smooth hRho hk.ne').of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  refine ⟨L,hL,R,hR,?_⟩
  intro r hr t w ref z hRef hZ s hs u hu
  let delta : CapRotation := (0,0,(0,0),u)
  have hDiff : ((t,w,ref,z) : CapRotation)-(t,w,ref,ref) = s • delta := by
    change (t-t,w-w,ref-ref,z-ref) = s • delta
    rw [sub_self,sub_self,hu]
    simp [delta]
    rfl
  have hw : ‖delta‖ = ‖u‖ := by simp [delta,Prod.norm_def]
  have hDeriv : fderiv ℝ (capRotationMixed rho) o delta = k*c*u.2 :=
    cap_rotation_derivative_on_sample hRho hk u
  have hRate := h (t,w,ref,ref) (t,w,ref,z) r hr hRef hZ
  rw [hDiff,norm_smul,hw,map_smul,smul_eq_mul,hDeriv,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hs] at hRate
  rw [show (capRotationMixed rho (t,w,ref,z) - capRotationMixed rho (t,w,ref,ref))/s - k*c*u.2
      = (capRotationMixed rho (t,w,ref,z) - capRotationMixed rho (t,w,ref,ref)-s*(k*c*u.2))/s by
        field_simp [hs.ne']]
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
  simpa only [mul_assoc,mul_comm ‖u‖ s] using hRate



private theorem growing_chart_radius
    {t w k m d B C L : ℝ} {x : ℝ × ℝ} (ht : 0 < t) (hd : 0 < d) (hB : 1 ≤ B)
    (hdRate : d ≤ C*(t+|w-k|)) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hm : |m-k| ≤ L*(t+|w-k|)) (hx : ‖x-(k,k)‖ ≤ L*(t+|w-k|))
    (hFit : (t+|w-k|)*B < 1) :
    ∀ a b : ℝ, |a-m| ≤ 2*t*d*B → |b-m| ≤ 2*t*d*B →
      ‖((t,w,x,(a,b)) : CapRotation)-(0,k,(k,k),(k,k))‖ ≤
        (1+L+2*C)*(t+|w-k|) := by
  intro a b ha hb
  let e := t+|w-k|
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hte : t ≤ e := le_add_of_nonneg_right (abs_nonneg _)
  have hw : |w-k| ≤ e := le_add_of_nonneg_left ht.le
  have hB₀ : 0 ≤ B := (zero_le_one : (0:ℝ) ≤ 1).trans hB
  have hTB : t*B ≤ 1 := (mul_le_mul_of_nonneg_right hte hB₀).trans hFit.le
  have hDisp : 2*t*d*B ≤ 2*C*e := calc
    _ = (2*d)*(t*B) := by ring
    _ ≤ 2*d := mul_le_of_le_one_right (by positivity) hTB
    _ ≤ _ := by linarith only [hdRate]
  have hBound (u : ℝ) (hu : |u-m| ≤ 2*t*d*B) : |u-k| ≤ (1+L+2*C)*e := by
    rw [show u-k = (u-m)+(m-k) by ring]
    exact (abs_add_le ..).trans ((add_le_add (hu.trans hDisp) hm).trans
      (by linarith only [he]))
  change max |t-0| (max |w-k| (max ‖x-(k,k)‖ (max |a-k| |b-k|))) ≤ _
  rw [sub_zero,abs_of_pos ht]
  have hfactor : 1 ≤ 1+L+2*C := by linarith
  have heFactor := le_mul_of_one_le_left he hfactor
  exact max_le (hte.trans heFactor) (max_le (hw.trans heFactor)
    (max_le (hx.trans (mul_le_mul_of_nonneg_right (by linarith) he))
      (max_le (hBound a ha) (hBound b hb))))

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactCurve
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit
open MovingCapWeakGap.ContactBranchActiveRateGeometry MovingCapWeakGap.ContactBranchSmallExcess
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity
open QuarticDepthInfima SignedDirectionGain

private theorem bounded_chart_error
    {H D k G₀ t d u v b E E₀ G M P N e B h F C L S J : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hd1 : d ≤ 1) (hte : t ≤ e)
    (hB : 1 ≤ B) (heB : e*B < 1) (hh : 1 ≤ h) (hWidth : h ≤ B)
    (hu : |u| ≤ h) (hv : |v| ≤ B) (hb : |b| ≤ h)
    (hF : 0 ≤ F) (hC : 0 ≤ C) (hL : 0 ≤ L) (hS : 0 ≤ S) (hJ : 0 ≤ J)
    (hEven : |(E-E₀)/(t^2*d^2)-((H+D)*u^2-2*D*(H/(H+D))*v)| ≤
      F*e*u^2+C*(t*|u|+t^2*|v|)*|v|+L*e*|v|)
    (hSep : |G-G₀| ≤ S*e)
    (hMix : |M/d+2*D*k*(H/(H+D))| ≤ J*e*B)
    (hPlus : P = E+G*(t*d*b)^2+2*t*(t*d*b)*Real.sqrt (1-(t*(t*d*b))^2)*M)
    (hMinus : N = E+G*(t*d*b)^2-2*t*(t*d*b)*Real.sqrt (1-(t*(t*d*b))^2)*M) :
    let even := (H+D)*u^2-2*D*(H/(H+D))*v+G₀*b^2
    let odd := 4*D*k*(H/(H+D))*b
    let K := F+S+2*C+L+2*(J+|2*D*k*(H/(H+D))|)
    |(P-E₀)/(t^2*d^2)-(even-odd)| ≤ K*(e*B*h) ∧
      |(N-E₀)/(t^2*d^2)-(even+odd)| ≤ K*(e*B*h) := by
  intro even odd K
  have he := ht.le.trans hte
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hh₀ : 0 ≤ h := zero_le_one.trans hh
  have hBase : e*B ≤ e*B*h := le_mul_of_one_le_right (by positivity) hh
  have htB := (mul_le_mul_of_nonneg_right hte hB₀).trans heB.le
  have ht2v : t^2*|v| ≤ e := calc
    _ ≤ t^2*B := mul_le_mul_of_nonneg_left hv (sq_nonneg t)
    _ = t*(t*B) := by ring
    _ ≤ t := mul_le_of_le_one_right ht.le htB
    _ ≤ e := hte
  have hsq (x : ℝ) (hx : |x| ≤ h) : x^2 ≤ B*h := by
    have hSquare := sq_le_sq.mpr (hx.trans_eq (abs_of_nonneg hh₀).symm)
    exact hSquare.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hWidth hh₀)
  have hEvenBound : |(E-E₀)/(t^2*d^2)-((H+D)*u^2-2*D*(H/(H+D))*v)| ≤
      (F+2*C+L)*(e*B*h) := by
    have h1 := mul_le_mul_of_nonneg_left (hsq u hu) (mul_nonneg hF he)
    have huPos := mul_le_mul hte hu (abs_nonneg _) he
    have hvPos := mul_le_mul_of_nonneg_left hh he
    have h2 : t*|u|+t^2*|v| ≤ 2*e*h := by nlinarith only [huPos,ht2v,hvPos]
    have h2' := mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) hv
      (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hv (mul_nonneg hL he)
    have h3' := mul_le_mul_of_nonneg_left hBase hL
    exact hEven.trans (by nlinarith only [h1,h2',h3,h3'])
  have ht₁ : t ≤ 1 := (le_mul_of_one_le_right ht.le hB).trans htB
  have hArgAbs : |t*(t*d*b)| ≤ e*B := by
    simp only [abs_mul,abs_of_pos ht,abs_of_pos hd]
    have htd : t*d ≤ 1 := (mul_le_of_le_one_right ht.le hd1).trans ht₁
    calc
      _ = (t*d)*(t*|b|) := by ring
      _ ≤ t*|b| := mul_le_of_le_one_left (by positivity) htd
      _ ≤ e*B := mul_le_mul hte (hb.trans hWidth) (abs_nonneg _) he
  have hArg := hArgAbs.trans_lt heB
  have hArgSq : (t*(t*d*b))^2 ≤ e*B := by
    have h := sq_le_sq.mpr (hArgAbs.trans_eq (abs_of_nonneg (mul_nonneg he hB₀)).symm)
    exact h.trans (by nlinarith only [mul_nonneg (mul_nonneg he hB₀) (sub_nonneg.mpr heB.le)])
  have ⟨hp,hn⟩ := combine_reflected_estimates ht hd hArg hEvenBound hSep hMix hPlus hMinus
  have hG := mul_le_mul_of_nonneg_left (hsq b hb) (mul_nonneg hS he)
  have hM := mul_le_mul_of_nonneg_left hArgSq (abs_nonneg (2*D*k*(H/(H+D))))
  have hOdd := mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (2:ℝ)))
    (add_le_add (le_refl (J*e*B)) hM) (by positivity) (by positivity)
  have hBound : (F+2*C+L)*(e*B*h)+S*e*b^2+
      2 * |b| * (J*e*B+|2*D*k*(H/(H+D))| *(t*(t*d*b))^2) ≤ K*(e*B*h) := by
    dsimp [K]
    nlinarith only [hG,hOdd]
  exact ⟨hp.trans hBound,hn.trans hBound⟩

private theorem rescaled_reflected_rate_local
    {rho k H D L A J C : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hρ : rho ∈ Ioo 0 1) (hk : 0 < k) (hD : 0 < D)
    (hDdef : D = radialCoefficient rho rho 1)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*(H/5)) (2*D))
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∃ δ > 0, ∀ (t w : ℝ) (x : ℝ × ℝ) (m d B h : ℝ),
      let e := t+|w-k|
      0 < t → e < δ → 0 < d → d ≤ 1 → d ≤ C*e → 1 ≤ B → e*B < 1 → 1 ≤ h → h ≤ B →
      capAt rho (t,w) ∈ Ioo 0 1 → 0 < 1-t*w →
      depths (t,x) ∈ depthTriangle 1 →
      movingGradient rho ((t,w),x) = 0 →
      IsLocalMin (fun r => normalizedReferenceExcess rho w (t,x,(r,r))) m →
      ‖x-(k,k)‖ ≤ L*e → |m-k| ≤ L*e → ‖((m,m) : ℝ × ℝ)-x‖ ≤ A*d →
      |(m-x.2)/d+H/(H+D)| ≤ J*e →
      ∀ u v b : ℝ, |u| ≤ h → |v| ≤ B → |b| ≤ h → 0 ≤ v →
      let r := m+t*d*u
      let z : ℝ × ℝ := (r,r+t^2*d*v)
      let c := t*d*b
      let Q := contactHessian rho (t,w) (depths (t,x),movingJointDirection rho (capAt rho (t,w)) w (t,x))
      let dir := movingJointDirection rho (capAt rho (t,w)) w (t,x)
      let E₀ := normalizedReferenceExcess rho w (t,x,(m,m))
      let even := (H+D)*u^2-2*D*(H/(H+D))*v+jointSeparation rho (0,k,k)*b^2
      let odd := 4*D*k*(H/(H+D))*b
      depths (t,z) ∈ depthTriangle 1 ∧ |t*c| < 1 ∧
      |((contactHessian rho (t,w) (depths (t,z),angleDirection dir (Real.arcsin (t*c)))-Q)/t^2-E₀)
        /(t^2*d^2)-(even-odd)| ≤ K*(e*B*h) ∧
      |((contactHessian rho (t,w) (depths (t,z),angleDirection dir (Real.pi-Real.arcsin (t*c)))-Q)/t^2-E₀)
        /(t^2*d^2)-(even+odd)| ≤ K*(e*B*h) := by
  obtain ⟨F,Rf,hF,hRf,hFace⟩ := face_quadratic_rate hρ hk.ne' hJac
  obtain ⟨T,Rt,hT,hRt,hIn⟩ := inward_reference_rate hρ hk.ne' hD.le hJac
  obtain ⟨S,Rs,hS,hRs,hSlope⟩ := scaled_normal_rate hρ hk.ne' hD hJac

  let o : CapRotation := (0,k,(k,k),(k,k))
  let L₀ := 1+L+2*C
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  let L₁ := 2*L₀
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  obtain ⟨M,hM,Rm,hRm,hMix⟩ := cap_rotation_sample_difference_rate hρ hk
  obtain ⟨hSepSmooth,hSepAt⟩ := cap_rotation_separation_smooth hρ hk
  obtain ⟨V,U,hU,hSepLip⟩ := hSepSmooth.exists_lipschitzOnWith
  let geom (p : CapRotation) := (p.1,p.2.1,p.2.2.2)
  have hGeom : Continuous geom := by unfold geom; fun_prop
  have hUevent : ∀ᶠ p in 𝓝 o, p ∈ U := hU
  obtain ⟨Rg,hRg,hGeom'⟩ := Metric.eventually_nhds_iff_ball.mp
    (hUevent.and ((hGeom.continuousAt (x := o)).eventually (variable_depth_geometry hρ hk)))
  let R := min Rg (min Rm (min Rf (min Rt Rs)))
  have hR : 0 < R := lt_min hRg (lt_min hRm (lt_min hRf (lt_min hRt hRs)))
  have hRle : R ≤ Rg ∧ R ≤ Rm ∧ R ≤ Rf ∧ R ≤ Rt ∧ R ≤ Rs := by
    dsimp [R]
    exact ⟨min_le_left .., (min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)),
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))),
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))⟩
  let Z := S*A+2*D*J
  let M₀ := M*L₁*(A+2)+2*D*k*(J+2)
  let G₁ := (V : ℝ)*L₀
  let K := F*L₁+G₁+2*T+Z*L₁+2*(M₀+|2*D*k*(H/(H+D))|)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hG₁ : 0 ≤ G₁ := by dsimp [G₁]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,hK,R/L₁,by positivity,?_⟩
  intro t w x m d B h e ht he hd hd1 hdRate hB heB hh hWidth hCap hDen hx hStat hMin hxL hmL hmA hmJ u v b hu hv hb hv₀
  dsimp only
  have hte : t ≤ e := le_add_of_nonneg_right (abs_nonneg _)
  have he₀ : 0 < e := ht.trans_le hte
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have ht1 := hte.trans ((le_mul_of_one_le_right he₀.le hB).trans heB.le)
  let r := m+t*d*u
  let n := t^2*d*v
  let z : ℝ × ℝ := (r,r+n)
  let η := L₁*e
  have hη : 0 < η := mul_pos hL₁ he₀
  have hηR : η < R := by
    dsimp [η]
    rw [mul_comm]
    exact (lt_div_iff₀ hL₁).mp he
  have hηe : e ≤ η := le_mul_of_one_le_left he₀.le (by dsimp [L₁,L₀]; linarith)
  obtain ⟨hz,_,hzJ⟩ := bounded_rescaled_depths ht ht1 hd hB₀ (hu.trans hWidth) hv hmA hmJ
  change ‖z-(m,m)‖ ≤ 2*t*d*B at hz
  have hz1 : |z.1-m| ≤ 2*t*d*B := (le_max_left _ _).trans hz
  have hz2 : |z.2-m| ≤ 2*t*d*B := (le_max_right _ _).trans hz
  have hPoint (q : ℝ × ℝ) (hq : ‖(t,w,x,q)-o‖ ≤ L₀*e) :
      (t,w,x,q) ∈ Metric.ball o η ∧ ‖(t,w,x,q)-o‖ ≤ η := by
    have hh : L₀*e < η := by dsimp [η,L₁]; linarith only [mul_pos hL₀ he₀]
    exact ⟨by rw [Metric.mem_ball,dist_eq_norm]; exact hq.trans_lt hh, hq.trans hh.le⟩
  have hNear (a c : ℝ) (ha : |a-m| ≤ 2*t*d*B) (hc : |c-m| ≤ 2*t*d*B) :=
    growing_chart_radius ht hd hB hdRate hC hL hmL hxL heB a c ha hc
  have hm0 : |m-m| ≤ 2*t*d*B := by rw [sub_self,abs_zero]; positivity
  have hpM := hPoint (m,m) (hNear _ _ hm0 hm0)
  have hpZ := hPoint z (hNear _ _ hz1 hz2)
  have hxNear : ‖(t,w,x,x)-o‖ ≤ L₀*e := by
    change max |t-0| (max |w-k| (max ‖x-(k,k)‖ ‖x-(k,k)‖)) ≤ _
    rw [sub_zero,abs_of_pos ht,max_self]
    have h := le_mul_of_one_le_left he₀.le (show 1 ≤ L₀ by dsimp [L₀]; linarith)
    exact max_le (hte.trans h) (max_le ((le_add_of_nonneg_left ht.le).trans h)
      (hxL.trans (mul_le_mul_of_nonneg_right (by dsimp [L₀]; linarith) he₀.le)))
  have hpX := hPoint x hxNear
  have hGeomX := (hGeom' (t,w,x,x) (Metric.ball_subset_ball (hηR.le.trans hRle.1) hpX.1)).2
  have ⟨hUZ,hGeomZ⟩ := hGeom' (t,w,x,z) (Metric.ball_subset_ball (hηR.le.trans hRle.1) hpZ.1)
  have hGZ : |capRotationSeparation rho (t,w,x,z)-jointSeparation rho (0,k,k)| ≤ G₁*e := by
    have hh := hSepLip.dist_le_mul (t,w,x,z) hUZ o (mem_of_mem_nhds hU)
    rw [hSepAt,Real.dist_eq,dist_eq_norm] at hh
    have hbound := mul_le_mul_of_nonneg_left (hNear _ _ hz1 hz2) V.coe_nonneg
    dsimp [G₁]
    linarith only [hh,hbound]
  have hzDep : depths (t,z) ∈ depthTriangle 1 :=
    depthTriangle_of_scaled ht hGeomZ.1
      (le_add_of_nonneg_right (by dsimp [n]; positivity)) hGeomZ.2.1
  have channel (q : ℝ) (hq : q ∈ Icc (min m r) (max m r)) : |q-m| ≤ 2*t*d*B :=
    (abs_sub_le_max_endpoints hq).trans (max_le hm0 hz1)
  have hF' := hFace t w x m (t*d*u) η hMin (fun q hq =>
    by
    obtain ⟨h1,h2⟩ := hPoint (q,q) (hNear _ _ (channel q hq) (channel q hq))
    exact ⟨Metric.ball_subset_ball (hηR.le.trans hRle.2.2.1) h1,h2⟩)
  have hT' := hIn t w x m r n (Metric.ball_subset_ball (hηR.le.trans hRle.2.2.2.1) hpM.1)
    (fun q hq => Metric.ball_subset_ball (hηR.le.trans hRle.2.2.2.1) (hPoint (r,q) (hNear _ _ hz1
      ((abs_sub_le_max_endpoints hq).trans (max_le hz1 hz2)))).1)
  have hS' := hSlope t w x m d η A J hd hA
    (Metric.ball_subset_ball (hηR.le.trans hRle.2.2.2.2) hpX.1) (Metric.ball_subset_ball (hηR.le.trans hRle.2.2.2.2) hpM.1) hStat
      (max_le hpX.2 hpM.2) hmA (hmJ.trans (mul_le_mul_of_nonneg_left hηe hJ))
  have hrm : r-m = t*d*u := by dsimp [r]; ring
  have hEven := combine_scaled_even_estimates
    (E := fun z => normalizedReferenceExcess rho w (t,x,z))
    (m := m) (u := u) (v := v) ht hd hF' (by simpa only [hrm] using hT') hS'

  let u₀ := d⁻¹ • (z-x)
  have hu₀ : z-x = d • u₀ := by
    dsimp [u₀]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hMixed := hMix η ⟨hη,hηR.trans_le hRle.2.1⟩ t w x z hpX.1 hpZ.1 hd u₀ hu₀
  have hZero := scaled_rotated_mixed_at_ref hGeomX.2.2
  change scaledRotatedMixed rho w (t,x,x) = 0 at hZero
  have hCoeff := radial_mixed_identity hRoot hρ
  have hCoeff' : -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) = 2*D := by
    rw [hDdef,← neg_div]
    convert hCoeff using 1
    ring
  change |(scaledRotatedMixed rho w (t,x,z)-scaledRotatedMixed rho w (t,x,x))/d -
    k*(-(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)))*u₀.2| ≤ M*η*‖u₀‖ at hMixed
  rw [hZero,sub_zero,hCoeff'] at hMixed
  have hu₂ : u₀.2 = (z.2-x.2)/d := by dsimp [u₀]; rw [div_eq_mul_inv]; ring
  have huNorm : ‖u₀‖ = ‖z-x‖/d := by
    dsimp [u₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), div_eq_mul_inv, mul_comm]
  rw [hu₂,huNorm,mul_comm k (2*D)] at hMixed
  have hTB : t*B ≤ 1 := (mul_le_mul_of_nonneg_right hte hB₀).trans heB.le
  have hZx : ‖z-x‖/d ≤ A+2 := by
    rw [div_le_iff₀ hd,show z-x = (z-(m,m))+((m,m)-x) by abel]
    calc
      _ ≤ ‖z-(m,m)‖+‖((m,m):ℝ×ℝ)-x‖ := norm_add_le _ _
      _ ≤ 2*t*d*B+A*d := add_le_add hz hmA
      _ ≤ (A+2)*d := by nlinarith only [mul_le_mul_of_nonneg_right hTB hd.le]
  let Mval := scaledRotatedMixed rho w (t,x,z)
  let U₀ := H/(H+D)
  have hMixB : |Mval/d+2*D*k*U₀| ≤ M₀*e*B := by
    rw [show Mval/d+2*D*k*U₀ = (Mval/d-2*D*k*((z.2-x.2)/d))+
      (2*D*k)*((z.2-x.2)/d+U₀) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul (2*D*k),abs_of_pos (by positivity : 0 < 2*D*k)]
    have h1 := hMixed.trans (mul_le_mul_of_nonneg_left hZx (by positivity : 0 ≤ M*η))
    have h2 : |(z.2-x.2)/d+U₀| ≤ (J+2)*e*B := by
      dsimp [U₀]
      have hJE := le_mul_of_one_le_right (mul_nonneg hJ he₀.le) hB
      have htB := mul_le_mul_of_nonneg_right hte hB₀
      exact hzJ.trans (by linarith only [hJE,htB])
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*D*k)
    have h4 : M*η*(A+2) ≤ (M*L₁*(A+2))*e*B := by
      rw [show M*η*(A+2) = M*L₁*(A+2)*e by dsimp [η]; ring]
      exact le_mul_of_one_le_right (by positivity) hB
    dsimp [M₀]
    linarith only [h1,h3,h4]
  have hArg : |t*(t*d*b)| < 1 := by
    simp only [abs_mul,abs_of_pos ht,abs_of_pos hd]
    have h1 : t*d ≤ 1 := (mul_le_of_le_one_right ht.le hd1).trans ht1
    calc
      _ = (t*d)*(t*|b|) := by ring
      _ ≤ t*|b| := mul_le_of_le_one_left (by positivity) h1
      _ ≤ e*B := mul_le_mul hte (hb.trans hWidth) (abs_nonneg _) he₀.le
      _ < 1 := heB
  obtain ⟨hp,hn⟩ := reflected_normalized_values hρ hRoot ht hCap hDen
    hGeomX.1 hGeomZ.1 hx hzDep hGeomX.2.2 hGeomZ.2.2 hArg
  have hEven' : _ := hEven
  obtain ⟨hplus,hminus⟩ := bounded_chart_error ht hd hd1 hte hB heB hh hWidth hu hv hb
    (by positivity : 0 ≤ F*L₁) hT (by positivity : 0 ≤ Z*L₁) hG₁ hM₀
    (by
      convert hEven' using 1
      dsimp [η,Z]
      ring)
    hGZ hMixB hp hn
  exact ⟨hzDep,hArg,hplus,hminus⟩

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


theorem actual_reflected_face_rate :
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
    ∃ (W : ℝ → ℝ) (R T K : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧ 0 ≤ K ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
        ∃ y ∈ cappedUnitDirections, Energy (t,w) y = Q (t,w) ∧
          ∀ z ∈ cappedUnitDirections, Energy (t,w) z = Q (t,w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      ∃ δ > 0, δ ≤ T ∧
        ∀ (t w B : ℝ), 0 < t → t < δ → |w-k| < δ → W t < w →
          1 ≤ B → (t+|w-k|)*B < 1 →
          ∀ y ∈ cappedUnitDirections, Energy (t,w) y = Q (t,w) →
          let x := scaledDepth t y.1
          let d := w-W t
          let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
          let I := Icc (k-R) (k+R)
          ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
            (∀ r ∈ I, E r = E m → r = m) ∧
            ∀ (h : ℝ), 1 ≤ h → h ≤ B → ∀ u v b : ℝ, |u| ≤ h → |v| ≤ B → |b| ≤ h → 0 ≤ v →
              let r := m+t*d*u
              let z : ℝ × ℝ := (r,r+t^2*d*v)
              let α := Real.arcsin (t*(t*d*b))
              let qp := Energy (t,w) (depths (t,z),angleDirection y.2 α)
              let qn := Energy (t,w) (depths (t,z),angleDirection y.2 (Real.pi-α))
              let E₀ := Q (t,w)+t^2*E m
              let even := (H+D)*u^2-2*a*v+G*b^2
              let odd := 4*k*a*b
              depths (t,z) ∈ depthTriangle 1 ∧ |t*(t*d*b)| < 1 ∧
              |(qp-E₀)/(t^4*d^2)-(even-odd)| ≤ K*((t+|w-k|)*B*h) ∧
                |(qn-E₀)/(t^4*d^2)-(even+odd)| ≤ K*((t+|w-k|)*B*h) := by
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
  obtain ⟨LW,IW,hIW,hLipW⟩ := (hW.of_le (by norm_num)).exists_lipschitzOnWith
  obtain ⟨K,hK,δ,hδ,hLocal⟩ := rescaled_reflected_rate_local (H := H) (D := D) (A := M+2)
    (L := L) (J := M+H/(H+D)*C) (C := 1+(LW:ℝ)) hRoot hρ hk hD rfl hJac'
    hL (by positivity) (by positivity) (by positivity)
  refine ⟨W,R,min T T₁,K,hW₀,hW,hR,lt_min hT hT₁,hK,?_,?_⟩
  · intro t w ht ht' hw
    apply hClass (t,w) _ ht
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact ⟨ht'.trans_le (min_le_right _ _), hw.trans_le (min_le_right _ _)⟩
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
  have hIW' : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), p.1 ∈ IW :=
    continuous_fst.continuousAt.eventually hIW
  have hInputs := hGap.and (hOpt.and (hSame₂.and (heSmall.and (hgSmall.and
    (hStat.and (hBranch.and (hJ'.and (hCapping.and (hGeo.and hIW')))))))))
  obtain ⟨δ',hδ',hIn⟩ := Metric.eventually_nhds_iff_ball.mp hInputs
  refine ⟨min δ' (min T T₁),lt_min hδ' (lt_min hT hT₁),min_le_right _ _,?_⟩
  intro t w B ht ht' hw hwW hB heB y hy hyQ x d E I
  let p : ℝ × ℝ := (t,w)
  have hp : p ∈ Metric.ball (0,k) δ' := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact ⟨ht'.trans_le (min_le_left _ _), hw.trans_le (min_le_left _ _)⟩
  obtain ⟨hpGap,hpOpt,hpSame,hpSmall,hpDS,hpStat,hpBranch,hpJ,hpCap,hpGeo,hpIW⟩ := hIn p hp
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
  have hWbound : |W t-k| ≤ (LW:ℝ)*t := by
    have hh := hLipW.dist_le_mul t hpIW 0 (mem_of_mem_nhds hIW)
    rwa [Real.dist_eq,Real.dist_eq,hW₀,sub_zero,abs_of_pos ht] at hh
  have hdRate : d ≤ (1+(LW:ℝ))*(t+|w-k|) := by
    change w-W t ≤ _
    have hh : |w-W t| ≤ |w-k|+|W t-k| := by
      rw [show w-W t = (w-k)-(W t-k) by ring]
      exact abs_sub ..
    have h₁ := hh.trans (add_le_add le_rfl hWbound)
    have h₂ := mul_nonneg LW.coe_nonneg (abs_nonneg (w-k))
    exact (le_abs_self _).trans (h₁.trans (by linarith only [ht.le,h₂]))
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
  intro h hh hWidth u v b hu hv hb hv₀ r z α qp qn Base even odd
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
  obtain ⟨hzDep,hArg,hPlus,hMinus⟩ := hLocal t w x m d B h ht heS hd hd1 hdRate hB heB hh hWidth hpCap.1 hpCap.2 hxDep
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
      ((H+D)*u^2-2*D*(H/(H+D))*v+G*b^2-4*D*k*(H/(H+D))*b)| ≤ K*((t+|w-k|)*B*h) at hPlus
  change |((Energy p (depths (t,z),angleDirection dir (Real.pi-α))-
    Energy p (depths (t,x),dir))/t^2-E m)/(t^2*d^2)-
      ((H+D)*u^2-2*D*(H/(H+D))*v+G*b^2+4*D*k*(H/(H+D))*b)| ≤ K*((t+|w-k|)*B*h) at hMinus
  rw [hDirV,scale,← hRead] at hPlus hMinus
  have hEven : (H+D)*u^2-2*D*(H/(H+D))*v+G*b^2 = even := by dsimp [even,a]; ring
  have hOdd : 4*D*k*(H/(H+D))*b = odd := by dsimp [odd,a]; ring
  rw [hEven,hOdd] at hPlus hMinus
  exact ⟨hzDep,hArg,hPlus,hMinus⟩

open Set MeasureTheory Filter
open scoped Topology
open scoped ENNReal symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open QuarticDepthInfima FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume



private theorem normalized_error_for_growing_width
    {e B V M K C L : ℝ} (hB : 1 ≤ B)
    (hComp : |V-M| ≤ L*e*B^3)
    (hModel : |M-K*(Real.sqrt B)^3| ≤ C*Real.sqrt B) :
    |V/(Real.sqrt B)^3-K| ≤ C*B⁻¹ + L*(e*B*Real.sqrt B) := by
  have hBpos := zero_lt_one.trans_le hB
  let s := Real.sqrt B
  have hs : 0 < s := Real.sqrt_pos.mpr hBpos
  have hss : s^2 = B := Real.sq_sqrt hBpos.le
  have hTriangle : |V-K*s^3| ≤ L*e*B^3+C*s := by
    rw [show V-K*s^3 = (V-M)+(M-K*s^3) by ring]
    exact (abs_add_le ..).trans (add_le_add hComp hModel)
  change |V/s^3-K| ≤ _
  rw [div_sub' (pow_ne_zero _ hs.ne'),mul_comm (s^3) K,abs_div,abs_of_pos (pow_pos hs _)]
  apply (div_le_iff₀ (pow_pos hs _)).mpr
  refine hTriangle.trans_eq ?_
  change _ = (C*B⁻¹ + L*(e*B*s))*s^3
  calc
    _ = L*(e*B*s)*s^3+C*(B⁻¹*B)*s := by
      rw [inv_mul_cancel₀ hBpos.ne',mul_one]
      have h4 : s^4 = B^2 := by rw [← hss]; ring
      calc
        L * e * B ^ 3 + C * s = L * (e * B) * B ^ 2 + C * s := by ring
        _ = L*(e*B)*s^4+C*s := by rw [h4]
        _ = _ := by ring
    _ = _ := by
      rw [show s^3 = B*s by rw [← hss]; ring]
      ring


theorem actual_localized_box_volume_bound :
    let readH (cn : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, sample, direction) := cn
      lineHessian (normalizeCost 1 0 weight cap) sample direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
      let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
      let H := 5*anchorScaleCoefficient rho 1
      let D := radialCoefficient rho rho 1
      let a := H*D/(H+D)
      let G := jointSeparation rho (0,k,k)
      let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
        readH (capAt rho p,p.1^5,y.1,y.2)
      let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
      ∃ (W : ℝ → ℝ) (R T : ℝ),
        W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
        (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
          ∃ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) ∧
            ∀ z ∈ cappedUnitDirections, energy (t,w) z = Q (t,w) →
              z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ ell : ℝ, ∃ C ≥ 0, ∃ L ≥ 0, ∃ B₀ ≥ 1, ∃ δ > 0, δ ≤ T ∧
          ∀ t w width : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          B₀ ≤ width → (t+|w-k|)*width < 1 →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            let I := Icc (k-R) (k+R)
            let e := t+|w-k|
            ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
              (∀ r ∈ I, E r = E m → r = m) ∧
              (∀ p ∈ box width, let z := sampleMap t d m p;
                depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1) ∧
              let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
              let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
              let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
              let V := volume.real ((plus ∆ minus) ∩ sampleMap t d m '' box width)
              |V/(t^4*d^3*(Real.sqrt width)^3) -
                16*k*(Real.sqrt (2*a))^3/(3*G*Real.sqrt (H+D))| ≤ C*width⁻¹ + L*(e*width*Real.sqrt width) := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨hρ,hA,_,hD,hk,_,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    have hGeometry := mem_of_mem_nhds (variable_depth_geometry hρ hk)
    simpa [G, capSep, movingCap] using hGeometry.2.2

  obtain ⟨W,R,T,L0,h0,hW,hR,hT,hL0,hClass,δ₀,hδ₀,hδT,hUniform⟩ :=
    actual_reflected_face_rate hRoot
  refine ⟨W,R,T,h0,hW,hR,hT,hClass,?_⟩
  intro ell
  obtain ⟨B₀,_,C,hC,hModel⟩ := growing_model_mass (ell := ell) (add_pos hH hD) hG ha hk
  obtain ⟨Cp,hCp,hStripP⟩ := quadratic_strip_linear_base (L := 4*k*a) (ell := ell)
    (add_pos hH hD) hG (show 0 < 2*a by positivity) hL0
  obtain ⟨Cn,hCn,hStripN⟩ := quadratic_strip_linear_base (L := -(4*k*a)) (ell := ell)
    (add_pos hH hD) hG (show 0 < 2*a by positivity) hL0
  let L := (Cp+Cn)*L0
  refine ⟨C,hC,L,by dsimp [L]; positivity,max 1 B₀,le_max_left ..,δ₀,hδ₀,hδT,?_⟩
  intro t w width ht htδ hwδ hw hWidth hFitWidth y hy hQ x d E I e
  have hwidth : 1 ≤ width := (le_max_left ..).trans hWidth
  have hB₀ : B₀ ≤ width := (le_max_right ..).trans hWidth
  obtain ⟨m,hm,hMin,hUnique,hEnergy⟩ := hUniform t w width ht
    htδ hwδ hw hwidth hFitWidth y hy hQ
  have hFit (p : Domain) (hp : p ∈ box width) :
      let z := sampleMap t d m p
      depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1 := by
    rcases p with ⟨⟨u,b⟩,v⟩
    obtain ⟨hz,hb,_,_⟩ := hEnergy width hwidth le_rfl u v b (abs_le.mpr hp.1.1)
      ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1
    exact ⟨hz,hb⟩
  refine ⟨m,hm,hMin,hUnique,hFit,?_⟩
  intro gate plus minus V
  let fP (z : ℝ × ℝ) := (H+D)*z.1^2+G*z.2^2-4*k*a*z.2
  let fN (z : ℝ × ℝ) := (H+D)*z.1^2+G*z.2^2+4*k*a*z.2
  have hP₀ : Measurable fP := by dsimp [fP]; fun_prop
  have hN₀ : Measurable fN := by dsimp [fN]; fun_prop
  have hd : 0 < d := sub_pos.mpr hw
  let η := L0*e*width^2
  have hScaleBound : η = L0*((t+|w-k|)*width*width) := by dsimp [η,e]; ring
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hηBound : η ≤ L0*width := by
    have hWidthPos : 0 < width := zero_lt_one.trans_le hwidth
    calc
      _ = (L0*width)*(e*width) := by dsimp [η]; ring
      _ ≤ (L0*width)*1 := mul_le_mul_of_nonneg_left hFitWidth.le (by positivity)
      _ = _ := mul_one _
  have hsp := hStripP hwidth hη hηBound
  have hsn := hStripN hwidth hη hηBound
  have hsn' : volume (box width ∩ {p : Domain | |fN p.1 - 2*a*p.2 - ell| ≤ η}) ≤
      ENNReal.ofReal (Cn * width * η) := by
    simpa only [fN, neg_mul, sub_neg_eq_add] using hsn
  have hCmp := actual_box_error_from_strips (rho := rho) (w := w) (Q := Q (t,w))
    (E := E m) (ell := ell) (η := η) ht hd
    ((zero_le_one : (0:ℝ) ≤ 1).trans hwidth) ha y.2 hP₀ hN₀
    (by positivity) (by positivity) hsp hsn' hFit
  have hError : |V/(t^4*d^3)-modelMass width (H+D) G a k ell| ≤
      Cp * width * η + Cn * width * η := by
    apply hCmp
    · rintro ⟨⟨u,b⟩,v⟩ hp
      have he := (hEnergy width hwidth le_rfl u v b (abs_le.mpr hp.1.1)
        ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1).2.2.1
      have hForm : fP (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2-4*k*a*b := by
        dsimp [fP]
        ring
      rw [show fP ((u,b),v).1-2*a*((u,b),v).2 = _ from hForm]
      rw [hScaleBound]
      exact he
    · rintro ⟨⟨u,b⟩,v⟩ hp
      have he := (hEnergy width hwidth le_rfl u v b (abs_le.mpr hp.1.1)
        ((abs_of_nonneg hp.2.1) ▸ hp.2.2) (abs_le.mpr hp.1.2) hp.2.1).2.2.2
      have hForm : fN (u,b)-2*a*v = (H+D)*u^2-2*a*v+G*b^2+4*k*a*b := by
        dsimp [fN]
        ring
      rw [show fN ((u,b),v).1-2*a*((u,b),v).2 = _ from hForm]
      rw [hScaleBound]
      exact he

  change |V / (t^4*d^3*(Real.sqrt width)^3) - _| ≤ C*width⁻¹ + L*(e*width*Real.sqrt width)
  rw [← div_div]
  apply normalized_error_for_growing_width hwidth
    (M := modelMass width (H+D) G a k ell) (L := (Cp+Cn)*L0) (C := C)
  · convert hError using 1
    dsimp [η]
    ring
  · exact hModel width hB₀


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate
