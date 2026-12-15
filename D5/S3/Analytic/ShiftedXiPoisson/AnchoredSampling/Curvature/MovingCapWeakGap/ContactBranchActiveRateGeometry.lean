/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRateGeometry
   generality: I
   mirror-B: none(waiver:shared-proof-helper-documented-by-its-consumers)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Quantitative local energy and angular coefficient estimates on the active depth chart. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateGeometry

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction QuarticDepthInfima
open SignedDirectionGain WeightedCappedLimit MovingCapWeakGap
open ContactBranchActiveLimit ContactBranchDisagreementCoefficient ContactBranchDisagreementVolume
open ContactBranchJointGeometry ContactBranchJointLimit ContactBranchSmallExcess
open ContactBranchUniformProfile ContactBranchVariableGeometry
open ContactCapCurvature ContactCurve ContactDeficit ContactJointDirection ContactMultiplier
open ContactOptimizerInvariantLaw ContactProfile ContactRegularity ContactSignedDensity
open ContactSlope ContactSublevelVolume ReflectedQuadraticSlice

private theorem normalized_energy_rate {e μ H D a s d L M ε R : ℝ} {x p : ℝ × ℝ}
    (hs : 0 < s) (hd : 0 < d) (hx : x.1 = x.2)
    (hMu : |μ/d-2*a| ≤ M*ε) (hp : |p.2| ≤ R)
    (hE :
      let z := activeDepthChart x s d p
      |e-(μ*(z.2-z.1)+H*(z.1-x.1)^2+D*(z.2-x.2)^2)| ≤ L*ε*s^2) :
    |(s^2-e)/s^2-(1-(H*p.1^2+D*(p.1+s/d*p.2)^2+2*a*p.2))| ≤ (L+M*R)*ε := by
  let z := activeDepthChart x s d p
  let Q := H*p.1^2+D*(p.1+s/d*p.2)^2
  let E := μ*(z.2-z.1)+H*(z.1-x.1)^2+D*(z.2-x.2)^2
  have hZ : z.2-z.1 = s^2/d*p.2 := by dsimp [z,activeDepthChart]; rw [hx]; ring
  have hX : z.1-x.1 = s*p.1 := by dsimp [z,activeDepthChart]; ring
  have hY : z.2-x.2 = s*(p.1+s/d*p.2) := by dsimp [z,activeDepthChart]; ring
  have hScale : E/s^2 = Q+(μ/d)*p.2 := by
    unfold E Q
    rw [hZ,hX,hY]
    field_simp [hs.ne',hd.ne']
    ring
  change |e-E| ≤ _ at hE
  have hScaled : |e/s^2-E/s^2| ≤ L*ε := by
    rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hs)]
    exact (div_le_iff₀ (sq_pos_of_pos hs)).2 hE
  have hOffset : |(μ/d-2*a)*p.2| ≤ M*ε*R := by
    rw [abs_mul]
    exact mul_le_mul hMu hp (abs_nonneg _) ((abs_nonneg _).trans hMu)
  have hRewrite : (s^2-e)/s^2-(1-(Q+2*a*p.2)) =
      -(e/s^2-E/s^2)-((μ/d-2*a)*p.2) := by
    rw [hScale,sub_div,div_self (sq_pos_of_pos hs).ne']
    ring
  change |(s^2-e)/s^2-(1-(Q+2*a*p.2))| ≤ _
  rw [hRewrite,show -(e/s^2-E/s^2)-((μ/d-2*a)*p.2) =
      -((e/s^2-E/s^2)+(μ/d-2*a)*p.2) by ring, abs_neg]
  exact (abs_add_le ..).trans ((add_le_add hScaled hOffset).trans_eq (by ring))

private theorem two_point_rate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p₀ : E}
    (h : ContDiffAt ℝ 2 f p₀) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ x ∈ Metric.ball p₀ R, ∀ y ∈ Metric.ball p₀ R,
      ‖f y-f x-fderiv ℝ f p₀ (y-x)‖ ≤ C*max ‖x-p₀‖ ‖y-p₀‖*‖y-x‖ := by
  let A := fderiv ℝ f p₀
  have hF : ContDiffAt ℝ 1 (fderiv ℝ f) p₀ :=
    h.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)
  obtain ⟨C,hC,hO⟩ := hF.differentiableAt_one.isBigO_sub.exists_nonneg
  have hD := h.eventually (by norm_num)
  have hNear : ∀ᶠ p in 𝓝 p₀, ‖fderiv ℝ f p-A‖ ≤ C*‖p-p₀‖ ∧ DifferentiableAt ℝ f p := by
    filter_upwards [hO.bound,hD] with p hp hh
    exact ⟨hp,hh.differentiableAt (by norm_num)⟩
  obtain ⟨R,hR,hBox⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨C,R,hC,hR,?_⟩
  intro x hx y hy
  let r := max ‖x-p₀‖ ‖y-p₀‖
  have hr : r < R := by
    rw [show r = max (dist x p₀) (dist y p₀) by simp [r,dist_eq_norm],max_lt_iff]
    exact ⟨hx,hy⟩
  have hxc : x ∈ Metric.closedBall p₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _
  have hyc : y ∈ Metric.closedBall p₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right _ _
  have hpoint (p : E) (hp : p ∈ Metric.closedBall p₀ r) :
      HasFDerivWithinAt (fun z => f z-A z) (fderiv ℝ f p-A) (Metric.closedBall p₀ r) p := by
    have hpb : p ∈ Metric.ball p₀ R := (Metric.mem_closedBall.mp hp).trans_lt hr
    exact ((hBox p hpb).2.hasFDerivAt.sub A.hasFDerivAt).hasFDerivWithinAt
  have hnorm (p : E) (hp : p ∈ Metric.closedBall p₀ r) :
      ‖fderiv ℝ f p-A‖ ≤ C*r := by
    have hpr : ‖p-p₀‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hp
    exact (hBox p (Metric.mem_closedBall.mp hp |>.trans_lt hr)).1.trans
      (mul_le_mul_of_nonneg_left hpr hC)
  have hdiff := (convex_closedBall p₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hpoint hnorm hxc hyc
  have he : f y-A y-(f x-A x) = f y-f x-A (y-x) := by rw [map_sub]; abel
  rw [he] at hdiff
  exact hdiff

private theorem depth_energy_rate {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let F (p z : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,z)
    let o : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ p x z : ℝ × ℝ, (p,x) ∈ Metric.ball o R → (p,z) ∈ Metric.ball o R →
        let u := z-x
        let grad := movingGradient rho (p,x)
        |F p z - F p x - (grad.1*u.1+grad.2*u.2) - (H*u.1^2+D*u.2^2)| ≤
          C*max ‖(p,x)-o‖ ‖(p,z)-o‖*‖u‖^2 := by
  intro F o H D
  obtain ⟨hρ,_,_,_,hk,_,hJac,_⟩ := moving_stationary_branch hRoot hkDef
  have hs := moving_gradient_smooth (w := k) (q := k) hρ hk.ne'
  obtain ⟨C,R,hC,hR,hGrad⟩ := two_point_rate hs
  have hF : ContDiffAt ℝ 3 (movingJointProfile rho) (0,k,k,k) :=
    (moving_joint_profile_smooth (w := k) (q := k) hρ hk.ne').1
  let lift (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  have hFlift : ContDiffAt ℝ 3 (movingJointProfile rho ∘ lift) o :=
    hF.comp o (by unfold lift; fun_prop)
  have hDiff : ∀ᶠ v in 𝓝 o, DifferentiableAt ℝ (movingJointProfile rho ∘ lift) v :=
    (hFlift.eventually (by norm_num)).mono (fun _ h => h.differentiableAt (by norm_num))
  obtain ⟨S,hS,hFBall⟩ := Metric.eventually_nhds_iff_ball.mp hDiff
  refine ⟨2*C,min R S,by positivity,lt_min hR hS,?_⟩
  intro p x z hx hz u grad
  let r := max ‖(p,x)-o‖ ‖(p,z)-o‖
  have hr : r < min R S := by
    rw [show r = max (dist (p,x) o) (dist (p,z) o) by simp [r,dist_eq_norm],max_lt_iff]
    exact ⟨hx,hz⟩
  let line (v : ℝ) := x+v • u
  have hxc : (p,x) ∈ Metric.closedBall o r := by
    rw [Metric.mem_closedBall,dist_eq_norm]; exact le_max_left _ _
  have hzc : (p,z) ∈ Metric.closedBall o r := by
    rw [Metric.mem_closedBall,dist_eq_norm]; exact le_max_right _ _
  have hline (v : ℝ) (hv : v ∈ Icc 0 1) : (p,line v) ∈ Metric.closedBall o r := by
    have h := (convex_closedBall o r) hxc hzc (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)
    convert h using 1
    apply Prod.ext
    · change p = (1-v) • p+v • p
      rw [← add_smul,sub_add_cancel,one_smul]
    · dsimp [line,u]
      rw [smul_sub,sub_smul,one_smul]
      abel
  let L := grad.1*u.1+grad.2*u.2
  let Q := H*u.1^2+D*u.2^2
  let g (v : ℝ) := F p (line v)-v*L-v^2*Q
  let diff (v : ℝ) := movingGradient rho (p,line v)-grad-(2*H*(v*u.1),2*D*(v*u.2))
  let dg (v : ℝ) := (diff v).1*u.1+(diff v).2*u.2
  have hderiv (v : ℝ) (hv : v ∈ Icc 0 1) : HasDerivAt g (dg v) v := by
    have hdist := Metric.mem_closedBall.mp (hline v hv)
    have hball : (p,line v) ∈ Metric.ball o S := hdist.trans_lt (hr.trans_le (min_le_right R S))
    have hFpart : DifferentiableAt ℝ (F p) (line v) := by
      have hPair : DifferentiableAt ℝ (fun y : ℝ × ℝ => (p,y)) (line v) :=
        by fun_prop
      exact (hFBall (p,line v) hball).comp (line v) hPair
    have hPath : HasDerivAt line u v := by
      simpa only [line,id_eq,one_smul] using ((hasDerivAt_id v).smul_const u).const_add x
    have hLine := hFpart.hasFDerivAt.comp_hasDerivAt v hPath
    have huBasis : u = u.1 • ((1,0):ℝ × ℝ) + u.2 • ((0,1):ℝ × ℝ) := by ext <;> simp
    have hApply : fderiv ℝ (F p) (line v) u =
        (movingGradient rho (p,line v)).1*u.1+(movingGradient rho (p,line v)).2*u.2 := by
      change _ = (fderiv ℝ (F p) (line v) (1,0))*u.1+(fderiv ℝ (F p) (line v) (0,1))*u.2
      conv_lhs => rw [huBasis]
      rw [map_add,map_smul,map_smul]
      ring
    rw [hApply] at hLine
    have hL := (hasDerivAt_id v).mul_const L
    have hQ := ((hasDerivAt_id v).pow 2).mul_const Q
    convert (hLine.sub hL).sub hQ using 1
    · rfl
    · simp [dg,diff,L,Q]
      ring
  have hcont : ContinuousOn g (Icc 0 1) := fun v hv => (hderiv v hv).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Ioo 0 1) := fun v hv =>
    (hderiv v (Ioo_subset_Icc_self hv)).differentiableAt.differentiableWithinAt
  obtain ⟨v,hv,hSlope⟩ := exists_deriv_eq_slope g zero_lt_one hcont hdiff
  rw [(hderiv v (Ioo_subset_Icc_self hv)).deriv,sub_zero,div_one] at hSlope
  have hg0 : g 0 = F p x := by simp [g,line]
  have hg1 : g 1 = F p z-L-Q := by simp [g,line,u,add_sub_cancel]
  have hTarget : F p z-F p x-L-Q = dg v := by rw [hSlope,hg0,hg1]; ring
  change |F p z-F p x-L-Q| ≤ _
  rw [hTarget]
  have hvr := Metric.mem_closedBall.mp (hline v (Ioo_subset_Icc_self hv))
  have hxR := hx.trans_le (min_le_left R S)
  have hvR := hvr.trans_lt (hr.trans_le (min_le_left R S))
  have hrate := hGrad (p,x) hxR (p,line v) hvR
  have hdiffEq : (p,line v)-(p,x) = (0,v • u) := by
    apply Prod.ext
    · exact sub_self p
    · simp [line]
  rw [hdiffEq] at hrate
  have hJac' : fderiv ℝ (movingGradient rho) o (0,v • u) = (2*H*(v*u.1),2*D*(v*u.2)) := by
    have he := congrArg (fun m : (ℝ × ℝ) →L[ℝ] ℝ × ℝ => m (v • u)) hJac
    change fderiv ℝ (movingGradient rho) o (0,v • u) = _ at he
    rw [he]
    ext <;> simp [diagonalMap,H,D] <;> ring
  rw [hJac'] at hrate
  change ‖diff v‖ ≤ _ at hrate
  have hn : ‖((0,v • u) : (ℝ × ℝ) × (ℝ × ℝ))‖ ≤ ‖u‖ := by
    rw [show ‖((0,v • u) : (ℝ × ℝ) × (ℝ × ℝ))‖ = ‖v • u‖ by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hv.1]
    simpa using mul_le_mul_of_nonneg_right hv.2.le (norm_nonneg u)
  have hmax : max ‖(p,x)-o‖ ‖(p,line v)-o‖ ≤ r :=
    max_le (le_max_left _ _) (by simpa [dist_eq_norm] using hvr)
  have hmix : ‖diff v‖ ≤ C*r*‖u‖ := by
    apply hrate.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmax hC) hn (norm_nonneg _)
      (mul_nonneg hC (le_trans (norm_nonneg _) (le_max_left _ _)))
  have hf₁ : |(diff v).1| ≤ ‖diff v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (diff v)
  have hf₂ : |(diff v).2| ≤ ‖diff v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le (diff v)
  have hu₁ : |u.1| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le u
  have hu₂ : |u.2| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le u
  calc
    |dg v| ≤ |(diff v).1| * |u.1| + |(diff v).2| * |u.2| := by
      simpa [dg,abs_mul] using abs_add_le ((diff v).1*u.1) ((diff v).2*u.2)
    _ ≤ (C*r*‖u‖)*‖u‖+(C*r*‖u‖)*‖u‖ := add_le_add
      (mul_le_mul (hf₁.trans hmix) hu₁ (abs_nonneg _) ((norm_nonneg _).trans hmix))
      (mul_le_mul (hf₂.trans hmix) hu₂ (abs_nonneg _) ((norm_nonneg _).trans hmix))
    _ = 2*C*r*‖u‖^2 := by ring

private theorem alignment_error_bound {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ t w x z,
      (t,w,x,x) ∈ Metric.ball o R → (t,w,x,z) ∈ Metric.ball o R →
        |normalizedReferenceExcess rho w (t,x,z) -
          (movingJointProfile rho (t,w,z) - movingJointProfile rho (t,w,x))| ≤
            C*t^2*‖z-x‖^2 := by
  intro o
  let base : Param := (0,k,k,k)
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  let contrast (p : CapRotation) := axisScaledMean rho (sample p)*axisGapCoord rho (ref p) -
    axisGapCoord rho (sample p)*axisScaledMean rho (ref p)
  have hRef : ContDiffAt ℝ 3 ref o := by unfold ref; fun_prop
  have hSample : ContDiffAt ℝ 3 sample o := by unfold sample; fun_prop
  obtain ⟨_,hS,hSPos,hE⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk.ne'
  have hSep : ContDiffAt ℝ 3 (capSep rho) base := hS
  have hMix : ContDiffAt ℝ 3 (capMix rho) base := moving_joint_mixed_smooth hRho hk.ne'
  have hGain : ContDiffAt ℝ 3 (capGain rho) base := hE
  have ht : ContDiffAt ℝ 3 (fun p : Param => p.1) base := by fun_prop
  have hGap : ContDiffAt ℝ 3 (axisGap rho) base := hSep.add ((ht.pow 4).mul hGain)
  have hGapPos : 0 < axisGap rho base := by simpa [axisGap,capSep,base] using hSPos
  have hLenArg : 0 < (base.1^2*capMix rho base)^2+(axisGap rho base)^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hGapPos)
  have hLenPos : 0 < axisLength rho base := Real.sqrt_pos.2 hLenArg
  have hLen : ContDiffAt ℝ 3 (axisLength rho) base :=
    ((((ht.pow 2).mul hMix).pow 2).add (hGap.pow 2)).sqrt hLenArg.ne'
  have hU : ContDiffAt ℝ 3 (axisScaledMean rho) base := hMix.neg.div hLen hLenPos.ne'
  have hV : ContDiffAt ℝ 3 (axisGapCoord rho) base := hGap.div hLen hLenPos.ne'
  have hSmooth : ContDiffAt ℝ 3 contrast o :=
    ((hU.comp o hSample).mul (hV.comp o hRef)).sub ((hV.comp o hSample).mul (hU.comp o hRef))
  obtain ⟨L,U,hUo,hLip⟩ := (hSmooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).exists_lipschitzOnWith
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp hUo
  have hEigen : ContinuousAt (eigenvalueGap rho ∘ sample) o := by
    have hBase : ContinuousAt (eigenvalueGap rho) (sample o) := by
      unfold eigenvalueGap
      exact ((hSep.pow 2).add ((contDiffAt_const (c := (4:ℝ))).mul
        (((ht.pow 2).mul hMix).pow 2))).continuousAt.sqrt
    exact hBase.comp hSample.continuousAt
  let B := eigenvalueGap rho (sample o) + 1
  have hB : 0 ≤ B := by unfold B eigenvalueGap; positivity
  obtain ⟨S,hS,hBound⟩ := Metric.eventually_nhds_iff_ball.mp
    (hEigen.eventually (Iio_mem_nhds (show (eigenvalueGap rho ∘ sample) o < B by simp [B])))
  refine ⟨B*(L:ℝ)^2,min R S,by positivity,lt_min hR hS,?_⟩
  intro t w x z hx hz
  have hSame : contrast (t,w,x,x) = 0 := by simp [contrast,ref,sample,mul_comm]
  have hzU := hBall (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hxU := hBall (Metric.ball_subset_ball (min_le_left _ _) hx)
  have hDiff : ‖((t,w,x,z) : CapRotation) - (t,w,x,x)‖ = ‖z-x‖ := by
    simp [Prod.norm_def]
  have hContrast : |contrast (t,w,x,z)| ≤ (L:ℝ)*‖z-x‖ := by
    have hLip' := lipschitzOnWith_iff_norm_sub_le.mp hLip hzU hxU
    simpa only [hSame,sub_zero,hDiff,Real.norm_eq_abs] using hLip'
  have hPow : contrast (t,w,x,z)^2 ≤ (L:ℝ)^2*‖z-x‖^2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hContrast 2
  have hEigenBound : eigenvalueGap rho (t,w,z) ≤ B :=
    (hBound _ (Metric.ball_subset_ball (min_le_right _ _) hz)).le
  have hEq : normalizedReferenceExcess rho w (t,x,z) -
      (movingJointProfile rho (t,w,z) - movingJointProfile rho (t,w,x)) =
        t^2*eigenvalueGap rho (t,w,z)*contrast (t,w,x,z)^2 := by
    unfold normalizedReferenceExcess contrast ref sample
    dsimp only
    ring
  rw [hEq, abs_of_nonneg (by unfold eigenvalueGap; positivity)]
  calc
    _ ≤ t^2*B*((L:ℝ)^2*‖z-x‖^2) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hEigenBound (sq_nonneg _)) hPow (sq_nonneg _)
      positivity
    _ = _ := by ring

private theorem reference_energy_rate {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let o : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
    let o' : CapRotation := (0,k,(k,k),(k,k))
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ t w x z,
      ((t,w),x) ∈ Metric.ball o R → ((t,w),z) ∈ Metric.ball o R →
      (t,w,x,x) ∈ Metric.ball o' R → (t,w,x,z) ∈ Metric.ball o' R →
      x.1 = x.2 →
      let grad := movingGradient rho ((t,w),x)
      grad.1+grad.2 = 0 →
      |normalizedReferenceExcess rho w (t,x,z) -
        (grad.2*(z.2-z.1)+H*(z.1-x.1)^2+D*(z.2-x.2)^2)| ≤
          C*(t^2+max ‖((t,w),x)-o‖ ‖((t,w),z)-o‖)*‖z-x‖^2 := by
  intro o o' H D
  obtain ⟨hRho,_,_,_,hk,_⟩ := moving_stationary_branch hRoot hkDef
  obtain ⟨C,R,hC,hR,hDepth⟩ := depth_energy_rate hRoot hkDef
  obtain ⟨B,S,hB,hS,hAngle⟩ := alignment_error_bound hRho hk
  refine ⟨C+B,min R S,add_nonneg hC hB,lt_min hR hS,?_⟩
  intro t w x z hx hz hxx hxz hEq grad hGrad
  have hD' := hDepth (t,w) x z (Metric.ball_subset_ball (min_le_left _ _) hx)
    (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hA' := hAngle t w x z (Metric.ball_subset_ball (min_le_right _ _) hxx)
    (Metric.ball_subset_ball (min_le_right _ _) hxz)
  let ref := movingJointProfile rho (t,w,z)-movingJointProfile rho (t,w,x)
  let lin := grad.2*(z.2-z.1)
  let quad := H*(z.1-x.1)^2+D*(z.2-x.2)^2
  let R' := max ‖((t,w),x)-o‖ ‖((t,w),z)-o‖
  have hLinear : grad.1*(z.1-x.1)+grad.2*(z.2-x.2) = lin := by
    rw [show grad.1 = -grad.2 by linarith only [hGrad], hEq]
    unfold lin
    ring
  have hBnd : |ref-lin-quad| ≤ C*R'*‖z-x‖^2 := by
    dsimp only at hD'
    change |ref-(grad.1*(z.1-x.1)+grad.2*(z.2-x.2))-quad| ≤ _ at hD'
    rw [hLinear] at hD'
    exact hD'
  have hAdd : normalizedReferenceExcess rho w (t,x,z) -
      (grad.2*(z.2-z.1)+H*(z.1-x.1)^2+D*(z.2-x.2)^2) =
        (normalizedReferenceExcess rho w (t,x,z)-ref)+(ref-lin-quad) := by
    unfold lin quad
    ring
  rw [hAdd]
  calc
    _ ≤ |normalizedReferenceExcess rho w (t,x,z)-ref|+|ref-lin-quad| := abs_add_le ..
    _ ≤ B*t^2*‖z-x‖^2+C*R'*‖z-x‖^2 := add_le_add hA' hBnd
    _ ≤ _ := by
      have hN : 0 ≤ R' := (norm_nonneg _).trans (le_max_left _ _)
      have hExtra : 0 ≤ (C*t^2+B*R')*‖z-x‖^2 := by positivity
      change _ ≤ (C+B)*(t^2+R')*‖z-x‖^2
      linarith only [show (C+B)*(t^2+R')*‖z-x‖^2 =
        (B*t^2*‖z-x‖^2+C*R'*‖z-x‖^2)+(C*t^2+B*R')*‖z-x‖^2 by ring, hExtra]

private theorem cap_rotation_separation_smooth {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ContDiffAt ℝ 1 (capRotationSeparation rho) o ∧
      capRotationSeparation rho o = jointSeparation rho (0,k,k) := by
  intro o
  let base : Param := (0,k,k,k)
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  have hRef : ContDiffAt ℝ 3 ref o := by unfold ref; fun_prop
  have hSample : ContDiffAt ℝ 3 sample o := by unfold sample; fun_prop
  obtain ⟨_,hS,hSPos,hE⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk.ne'
  have hSep : ContDiffAt ℝ 3 (capSep rho) base := hS
  have hMix : ContDiffAt ℝ 3 (capMix rho) base := moving_joint_mixed_smooth hRho hk.ne'
  have hGain : ContDiffAt ℝ 3 (capGain rho) base := hE
  have ht : ContDiffAt ℝ 3 (fun p : Param => p.1) base := by fun_prop
  have hGap : ContDiffAt ℝ 3 (axisGap rho) base := hSep.add ((ht.pow 4).mul hGain)
  have hGapPos : 0 < axisGap rho base := by simpa [axisGap,capSep,base] using hSPos
  have hLenPos : 0 < axisLength rho base := Real.sqrt_pos.2
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hGapPos))
  have hLen : ContDiffAt ℝ 3 (axisLength rho) base :=
    ((((ht.pow 2).mul hMix).pow 2).add (hGap.pow 2)).sqrt (ne_of_gt
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hGapPos)))
  have hU : ContDiffAt ℝ 3 (axisScaledMean rho) base := hMix.neg.div hLen hLenPos.ne'
  have hV : ContDiffAt ℝ 3 (axisGapCoord rho) base :=
    hGap.div hLen hLenPos.ne'
  have hT : ContDiffAt ℝ 3 (fun p : CapRotation => p.1^2) o := by fun_prop
  have hUr := hT.mul (hU.comp o hRef)
  have hVr := hV.comp o hRef
  have hSs := hSep.comp o hSample
  have hMs := hT.mul (hMix.comp o hSample)
  refine ⟨?_,?_⟩
  · have h := (hSs.mul ((hVr.pow 2).sub (hUr.pow 2))).sub
      (((contDiffAt_const (c := (4:ℝ))).mul hMs |>.mul hUr).mul hVr)
    exact h.of_le (by norm_num)
  · exact (rotated_separation_extension (q := k) hRho hk.ne' hk.ne').2

private theorem separation_rate {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ p ∈ Metric.ball o R,
      |capRotationSeparation rho p-jointSeparation rho (0,k,k)| ≤ C*‖p-o‖ := by
  intro o
  obtain ⟨hSmooth,hVal⟩ := cap_rotation_separation_smooth hRho hk
  obtain ⟨C,hC,hO⟩ := hSmooth.differentiableAt_one.isBigO_sub.exists_nonneg
  obtain ⟨R,hR,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hO.bound
  refine ⟨C,R,hC,hR,fun p hp => ?_⟩
  have h := hBall p hp
  simpa only [hVal, Real.norm_eq_abs] using h

private theorem rotation_rate {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ (t w : ℝ) (ref z : ℝ × ℝ),
        (t,w,ref,ref) ∈ Metric.ball o R →
        (t,w,ref,z) ∈ Metric.ball o R →
        ∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, z-ref = s • u →
          |(capRotationMixed rho (t,w,ref,z)-capRotationMixed rho (t,w,ref,ref))/s -
            2*radialCoefficient rho rho 1*k*u.2| ≤
              C*max ‖((t,w,ref,ref) : CapRotation)-o‖ ‖((t,w,ref,z) : CapRotation)-o‖*‖u‖ := by
  intro o
  obtain ⟨C,R,hC,hR,hB⟩ := two_point_rate ((cap_rotation_smooth hRho hk.ne').of_le (by norm_num))
  refine ⟨C,R,hC,hR,?_⟩
  intro t w ref z hx hy s hs u hu
  let delta : CapRotation := (0,0,(0,0),u)
  have hDiff : ((t,w,ref,z) : CapRotation) - (t,w,ref,ref) = s • delta := by
    change (t-t,w-w,ref-ref,z-ref) = _
    rw [sub_self,sub_self,hu]
    simp [delta]
    rfl
  have hNorm : ‖delta‖ = ‖u‖ := by
    have hZero : ((0,0) : ℝ × ℝ) = 0 := rfl
    simp [delta,hZero,Prod.norm_def]
  have hLine := hB (t,w,ref,ref) hx (t,w,ref,z) hy
  simp only [hDiff, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hLine
  rw [hNorm] at hLine
  have hDer := cap_rotation_derivative_on_sample hRho hk u
  dsimp only at hDer
  have hCoef : -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) = 2*radialCoefficient rho rho 1 := by
    have h := radial_mixed_identity hRoot hRho
    rw [← neg_div]
    convert h using 1
    ring
  rw [hCoef,mul_comm k] at hDer
  change fderiv ℝ (capRotationMixed rho) o delta = _ at hDer
  rw [hDer] at hLine
  rw [show (capRotationMixed rho (t,w,ref,z)-capRotationMixed rho (t,w,ref,ref))/s -
      2*radialCoefficient rho rho 1*k*u.2 =
      (capRotationMixed rho (t,w,ref,z)-capRotationMixed rho (t,w,ref,ref) -
       s*(2*radialCoefficient rho rho 1*k*u.2))/s by field_simp [hs.ne']]
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  simpa only [mul_assoc, mul_comm ‖u‖ s] using hLine

/-- The anisotropically scaled chart coordinates stay bounded when the slice scale is at most the setback. -/
theorem chart_scaled_shift {s d R : ℝ} (hs : 0 < s) (hd : 0 < d) (hsd : s ≤ d)
    {p : ℝ × ℝ} (hp : ‖p‖ ≤ R) :
    ‖((p.1,p.1+s/d*p.2) : ℝ × ℝ)‖ ≤ 2*R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hp
  have h1 : |p.1| ≤ R := (norm_fst_le p).trans hp
  have h2 : |p.2| ≤ R := (norm_snd_le p).trans hp
  have hRatio : 0 ≤ s/d ∧ s/d ≤ 1 := ⟨by positivity,(div_le_one hd).2 hsd⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  refine ⟨h1.trans (by linarith only [hR]),?_⟩
  have h' : |s/d*p.2| ≤ R := by
    rw [abs_mul,abs_of_nonneg hRatio.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hRatio.2).trans h2
  exact ((abs_add_le p.1 (s/d*p.2)).trans (add_le_add h1 h')).trans_eq (by ring)

/-- A bounded active chart stays close to the limiting depth and cap parameters. -/
theorem chart_proximity {t w s d R K k r : ℝ} {x p : ℝ × ℝ}
    (ht : 0 ≤ t) (hs : 0 < s) (hd : 0 < d) (hsd : s ≤ d)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hr : 0 ≤ r) (htr : t ≤ r) (hsr : s ≤ r)
    (hw : |w-k| ≤ K*r) (hx : ‖x-(k,k)‖ ≤ K*r) (hp : ‖p‖ ≤ R) :
    let z := activeDepthChart x s d p
    let o : CapRotation := (0,k,(k,k),(k,k))
    let o' : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
    ‖((t,w,x,x) : CapRotation)-o‖ ≤ (1+K+2*R)*r ∧
    ‖((t,w,x,z) : CapRotation)-o‖ ≤ (1+K+2*R)*r ∧
    ‖(((t,w),x) : (ℝ × ℝ) × (ℝ × ℝ))-o'‖ ≤ (1+K+2*R)*r ∧
    ‖(((t,w),z) : (ℝ × ℝ) × (ℝ × ℝ))-o'‖ ≤ (1+K+2*R)*r ∧
    ‖z-x‖ ≤ s*(2*R) := by
  intro z o o'
  let q : ℝ × ℝ := (p.1,p.1+s/d*p.2)
  have hq : ‖q‖ ≤ 2*R := chart_scaled_shift hs hd hsd hp
  have hz : z-x = s • q := by dsimp only [z,q]; rw [active_depth_eq_shift,add_sub_cancel_right]
  have hdist : ‖z-x‖ ≤ s*(2*R) := by
    rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left hq hs.le
  have hzK : ‖z-(k,k)‖ ≤ (K+2*R)*r := by
    rw [show z-(k,k) = (z-x)+(x-(k,k)) by abel]
    apply (norm_add_le ..).trans
    have hh := add_le_add (hdist.trans (mul_le_mul_of_nonneg_right hsr (by positivity))) hx
    exact hh.trans_eq (by ring)
  have hT : |t-0| ≤ (1+K+2*R)*r := by
    rw [sub_zero,abs_of_nonneg ht]
    exact htr.trans (by nlinarith only [mul_nonneg hK hr,mul_nonneg hR hr])
  have hWK : |w-k| ≤ (1+K+2*R)*r := hw.trans (by nlinarith only [hr,mul_nonneg hR hr])
  have hXK : ‖x-(k,k)‖ ≤ (1+K+2*R)*r := hx.trans (by nlinarith only [hr,mul_nonneg hR hr])
  have hZK : ‖z-(k,k)‖ ≤ (1+K+2*R)*r := hzK.trans (by nlinarith only [hr])
  have hA (y : ℝ × ℝ) (hy : ‖y-(k,k)‖ ≤ (1+K+2*R)*r) :
      ‖((t,w,x,y) : CapRotation)-o‖ ≤ (1+K+2*R)*r := by
    change ‖(t-0,w-k,x-(k,k),y-(k,k))‖ ≤ _
    rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le hT (max_le hWK (max_le hXK hy))
  have hB (y : ℝ × ℝ) (hy : ‖y-(k,k)‖ ≤ (1+K+2*R)*r) :
      ‖(((t,w),y) : (ℝ × ℝ) × (ℝ × ℝ))-o'‖ ≤ (1+K+2*R)*r := by
    change ‖((t-0,w-k),y-(k,k))‖ ≤ _
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (max_le hT hWK) hy
  exact ⟨hA x hXK,hA z hZK,hB x hXK,hB z hZK,hdist⟩

/-- On a bounded active chart, the coefficients of the quadratic model and its angular slices have linear error bounds. -/
theorem chart_coefficients {rho k R K : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hR : 0 ≤ R) (hK : 0 ≤ K) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0,k,k)
    let A := H*D/(H+D)
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {t w s d : ℝ} {x p : ℝ × ℝ},
      0 < t → 0 < s → 0 < d → s ≤ d → t+d+s < δ →
      |w-k| ≤ K*(t+d+s) → ‖x-(k,k)‖ ≤ K*(t+d+s) → ‖p‖ ≤ R →
      x.1 = x.2 →
      let g := movingGradient rho ((t,w),x)
      g.1+g.2 = 0 → |g.2/d-2*A| ≤ K*(t+d+s) →
      let z := activeDepthChart x s d p
      let E := H*p.1^2+D*(p.1+s/d*p.2)^2+2*A*p.2
      let m := (2*D*k)*(p.1+s/d*p.2)
      |((s^2-normalizedReferenceExcess rho w (t,x,z))/s^2)-(1-E)| ≤ C*(t+d+s) ∧
      |scaledRotatedMixed rho w (t,x,z)/s-m| ≤ C*(t+d+s) ∧
      |rotatedSeparation rho w (t,x,z)-G| ≤ C*(t+d+s) := by
  intro H D G A
  obtain ⟨hRho,_,_,_,hk,_⟩ := moving_stationary_branch hRoot hkDef
  obtain ⟨Cu,Ru,hCu,hRu,hEnergy⟩ := reference_energy_rate hRoot hkDef
  obtain ⟨Cv,Rv,hCv,hRv,hMix⟩ := rotation_rate hRoot hRho hk
  obtain ⟨Cg,Rg,hCg,hRg,hSep⟩ := separation_rate hRho hk
  obtain ⟨Rb,hRb,hGeo⟩ := Metric.eventually_nhds_iff_ball.mp (variable_depth_geometry hRho hk)
  let L := 1+K+2*R
  let η := min (min Ru Rv) (min Rg Rb)
  have hL : 0 < L := by unfold L; linarith only [hK,hR]
  have hη : 0 < η := lt_min (lt_min hRu hRv) (lt_min hRg hRb)
  let Eu := Cu*(1+L)*(2*R)^2+K*R
  let Mu := Cv*L*(2*R)
  let Se := Cg*L
  let C := Eu+Mu+Se
  refine ⟨C,min 1 (η/L),by unfold C Eu Mu Se; positivity,lt_min zero_lt_one (div_pos hη hL),?_⟩
  intro t w s d x p ht hs hd hsd hδ hw hx hp hxDiag g hStat hMu z E m
  let r := t+d+s
  let o : CapRotation := (0,k,(k,k),(k,k))
  let o' : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  have hr : 0 ≤ r := by unfold r; positivity
  have htr : t ≤ r := by unfold r; linarith only [hd,hs]
  have hsr : s ≤ r := by unfold r; linarith only [ht,hd]
  obtain ⟨h0,h1,h2,h3,hDist⟩ := chart_proximity ht.le hs hd hsd hR hK hr htr hsr hw hx hp
  have hSmall : L*r < η :=
    mul_comm r L ▸ (lt_div_iff₀ hL).1 (hδ.trans_le (min_le_right _ _))
  have hBu (y : ℝ × ℝ) (hy : ‖(((t,w),y) : (ℝ × ℝ) × (ℝ × ℝ))-o'‖ ≤ L*r) :
      ((t,w),y) ∈ Metric.ball o' Ru := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hy.trans_lt (hSmall.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hBv (u : CapRotation) (hu : ‖u-o‖ ≤ L*r) :
      u ∈ Metric.ball o (min Ru (min Rv Rg)) := by
    rw [Metric.mem_ball,dist_eq_norm]
    apply hu.trans_lt
    apply hSmall.trans_le
    exact le_min ((min_le_left _ _).trans (min_le_left _ _))
      (le_min ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _)))
  have hu := hEnergy t w x z (hBu x h2) (hBu z h3)
    (Metric.ball_subset_ball (min_le_left _ _) (hBv _ h0))
    (Metric.ball_subset_ball (min_le_left _ _) (hBv _ h1)) hxDiag hStat
  have ht1 : t ≤ 1 := htr.trans (hδ.trans_le (min_le_left _ _)).le
  have ht2 : t^2 ≤ r := (by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)] : t^2 ≤ t).trans htr
  have hSq : ‖z-x‖^2 ≤ s^2*(2*R)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hDist 2
  have hU : |normalizedReferenceExcess rho w (t,x,z) -
      (g.2*(z.2-z.1)+H*(z.1-x.1)^2+D*(z.2-x.2)^2)| ≤
        (Cu*(1+L)*(2*R)^2)*r*s^2 := by
    apply hu.trans
    calc
      _ ≤ Cu*(r+L*r)*(s^2*(2*R)^2) := by
        have hh := add_le_add ht2 (max_le h2 h3)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hh hCu) hSq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hEner := normalized_energy_rate hs hd hxDiag hMu ((norm_snd_le p).trans hp) hU
  let q : ℝ × ℝ := (p.1,p.1+s/d*p.2)
  have hq := chart_scaled_shift hs hd hsd hp
  have hShift : z-x = s • q := by unfold z q; rw [active_depth_eq_shift,add_sub_cancel_right]
  have hV := hMix t w x z (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hBv _ h0))
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hBv _ h1)) hs q hShift
  have hxGeo : (t,w,x) ∈ Metric.ball ((0,k,k,k) : Param) Rb := by
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(t-0,w-k,x-(k,k))‖ < _
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    have hx' := h0
    change ‖(t-0,w-k,x-(k,k),x-(k,k))‖ ≤ L*r at hx'
    rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_self] at hx'
    exact hx'.trans_lt (hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hSelf := scaled_rotated_mixed_at_ref (hGeo (t,w,x) hxGeo).2.2
  change |(scaledRotatedMixed rho w (t,x,z)-scaledRotatedMixed rho w (t,x,x))/s-m| ≤ _ at hV
  rw [hSelf,sub_zero] at hV
  have hG' := hSep (t,w,x,z) (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hBv _ h1))
  have hEu : 0 ≤ Eu := by unfold Eu; positivity
  have hMu' : 0 ≤ Mu := by unfold Mu; positivity
  have hSe : 0 ≤ Se := by unfold Se; positivity
  refine ⟨hEner.trans (mul_le_mul_of_nonneg_right ?_ hr),hV.trans ?_,hG'.trans ?_⟩
  · unfold C
    linarith only [hMu',hSe]
  · calc
      _ ≤ Cv*(L*r)*(2*R) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (max_le h0 h1) hCv) hq (norm_nonneg _) (by positivity)
      _ = Mu*r := by unfold Mu; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith only [hEu,hSe]) hr
  · calc
      _ ≤ Cg*(L*r) := mul_le_mul_of_nonneg_left h1 hCg
      _ = Se*r := by unfold Se; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith only [hEu,hMu']) hr

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateGeometry
