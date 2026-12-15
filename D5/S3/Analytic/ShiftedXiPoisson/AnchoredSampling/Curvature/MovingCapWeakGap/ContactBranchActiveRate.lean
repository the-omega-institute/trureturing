/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Quantitative comparison between active moving-cap disagreement volume and the tilted contact profile. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.CenteredRate.AngularIntegral
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.CenteredRate.ReferenceRates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateIntegral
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

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate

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
open ContactBranchActiveRateIntegral CenteredRate.AngularIntegral CenteredRate.ReferenceRates

private theorem active_support_bound {ι : Type*} {F : Filter ι}
    {time : ι → ℝ} (ht : Tendsto time F (𝓝 0)) (hPos : ∀ᶠ i in F, 0 < time i)
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {w : ι → ℝ} (hw : Tendsto w F (𝓝 k))
    {x : ι → ℝ × ℝ}
    (hX : ∀ᶠ i in F,
      let dir := movingJointDirection rho (capAt rho (time i,w i)) (w i) (time i,x i)
      (depths (time i,x i),dir) ∈ cappedUnitDirections ∧
        contactHessian rho (time i,w i) (depths (time i,x i),dir) = contactInfimum rho (time i,w i))
    (hEq : ∀ᶠ i in F, (x i).1 = (x i).2)
    {s d : ι → ℝ} (hs : Tendsto s F (𝓝 0))
    (hS : ∀ᶠ i in F, 0 < s i)
    (hD : ∀ᶠ i in F, 0 < d i)
    {a : ℝ} (ha : 0 < a)
    (hMu : ∀ᶠ i in F, a*d i ≤ (movingGradient rho ((time i,w i),x i)).2) :
    ∃ R > 0, ∀ᶠ i in F,
      let dir := movingJointDirection rho (capAt rho (time i,w i)) (w i) (time i,x i)
      ∀ (p : ℝ × ℝ) (b : ℝ),
        (activeDepthChart (x i) (s i) (d i) p,b) ∈ branchDisagreementEvent rho (w i) ((s i)^2) dir (time i) →
          ‖p‖ < R := by
  subst k
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let H (i : ι) := contactHessian rho (time i,w i)
  let Q (i : ι) := contactInfimum rho (time i,w i)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let G := jointSeparation rho (0,k,k)
  let η := min (5*A) (min D G)/2
  obtain ⟨hRho,hA,_,hDcoef,hk,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hG : 0 < G := by
    obtain ⟨_,_,hpos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hpos
  change 0 < A at hA
  change 0 < D at hDcoef
  have hη : 0 < η := half_pos (lt_min (by positivity) (lt_min hDcoef hG))
  have hη₁ : 2*η ≤ 5*A := by dsimp [η]; linarith only [min_le_left (5*A) (min D G)]
  have hη₂ : 2*η ≤ D := by
    dsimp [η]
    linarith only [(min_le_right (5*A) (min D G)).trans (min_le_left D G)]
  have hη₃ : η ≤ G := by
    dsimp [η]
    linarith only [(min_le_right (5*A) (min D G)).trans (min_le_right D G),hG]
  obtain ⟨_,_,α,hα,hModel⟩ := moving_cap_joint_depth_direction_error hRoot η hη
  let R := max (Real.sqrt (1/η)) (1/a)
  have hR : 0 < R := (one_div_pos.2 ha).trans_le (le_max_right _ _)
  refine ⟨R,hR,?_⟩
  have hPath := ht.prodMk_nhds hw
  have hSmall : ∀ᶠ i in F, (s i)^2 < α :=
    (hs.pow 2).eventually (Iio_mem_nhds (by simpa using hα))
  filter_upwards [hX,hEq,hS,hD,hMu,hPos,hSmall,hPath.eventually hModel,
    hPath.eventually (moving_cap_contact_observation_independent hRoot)] with
    i hXt hEq hSt hDt hMu htt hSmall hModel hInv
  intro dir p b hb
  let z := activeDepthChart (x i) (s i) (d i) p
  change (depths (time i,x i),dir) ∈ cappedUnitDirections ∧
    H i (depths (time i,x i),dir) = Q i at hXt
  obtain ⟨y,hy,hyQ,hμ,_,_,hNear⟩ := hModel htt
  obtain ⟨hyDepth,_,_⟩ := hInv htt (depths (time i,x i),dir) hXt.1 hXt.2 y hy hyQ
  have hxEq : scaledDepth (time i) y.1 = x i := by
    rw [show y.1 = depths (time i,x i) from hyDepth]
    exact scaled_depth_of_depths htt.ne' (x i)
  have hClose (θ : ℝ) (hGate : (restoredDepth (time i) z,θ) ∈
      contactSamples (H i) dir (Q i+(s i)^2*(time i)^2)) : ‖p‖ < R := by
    let sample := (restoredDepth (time i) z,angleDirection dir θ)
    have hSample : sample ∈ cappedUnitDirections :=
      ⟨hGate.1,angleDirection_unit hXt.1.2 θ⟩
    have hPass : H i sample < Q i+(s i)^2*(time i)^2 := hGate.2
    have hThreshold : Q i+(s i)^2*(time i)^2 < Q i+α*(time i)^2 :=
      add_lt_add_right (mul_lt_mul_of_pos_right hSmall (sq_pos_of_pos htt)) _
    have hClose := hNear sample hSample (hPass.trans hThreshold)
    have hz' : scaledDepth (time i) sample.1 = z := scaledDepth_of_restored htt.ne' z
    have hzOrd : z.1 ≤ z.2 := by rw [← hz']; exact scaledDepth_feasible htt hSample.1
    have hp₂ : 0 ≤ p.2 := (active_chart_order hEq hSt hDt p).mp hzOrd
    have htEnergy : (H i sample-Q i)/(time i)^2 < (s i)^2 :=
      (div_lt_iff₀ (sq_pos_of_pos htt)).2 (by linarith only [hPass])
    let μ := (movingGradient rho ((time i,w i),x i)).2
    let B := (directionDet y.2 sample.2/(time i))^2
    have hEst := hClose.2
    change |(H i sample-Q i)/(time i)^2 -
        ((movingGradient rho ((time i,w i),scaledDepth (time i) y.1)).2*
          ((scaledDepth (time i) sample.1).2-(scaledDepth (time i) sample.1).1)+
          5*A*((scaledDepth (time i) sample.1).1-(scaledDepth (time i) y.1).1)^2+
          D*((scaledDepth (time i) sample.1).2-(scaledDepth (time i) y.1).2)^2+G*B)| ≤
      η*(((scaledDepth (time i) sample.1).1-(scaledDepth (time i) y.1).1)^2+
         ((scaledDepth (time i) sample.1).2-(scaledDepth (time i) y.1).2)^2+B) at hEst
    rw [hz',hxEq] at hEst
    have hBudget : μ*(z.2-z.1)+η*(z.1-(x i).1)^2 < (s i)^2 := by
      have hL := (abs_le.mp hEst).1
      have hTerm₁ := mul_nonneg (show 0 ≤ 5*A-2*η by linarith only [hη₁])
        (sq_nonneg (z.1-(x i).1))
      have hTerm₂ := mul_nonneg (show 0 ≤ D-η by linarith only [hη₂,hη])
        (sq_nonneg (z.2-(x i).2))
      have hTerm₃ := mul_nonneg (sub_nonneg.mpr hη₃) (show 0 ≤ B by dsimp [B]; positivity)
      change a*d i ≤ μ at hMu
      nlinarith only [hL,htEnergy,hTerm₁,hTerm₂,hTerm₃]
    have hTangent : z.1-(x i).1 = s i*p.1 := by dsimp [z,activeDepthChart]; ring
    have hNormal : z.2-z.1 = (s i)^2/d i*p.2 := by dsimp [z,activeDepthChart]; rw [hEq]; ring
    rw [hTangent,hNormal] at hBudget
    have hNormalNonneg : 0 ≤ (s i)^2/d i*p.2 := by positivity
    have hMuNonneg : 0 ≤ μ := (mul_pos ha hDt).le.trans hMu
    have hNormalTerm := mul_nonneg hMuNonneg hNormalNonneg
    have hExp : η*(s i*p.1)^2 = (s i)^2*(η*p.1^2) := by ring
    have hU : η*p.1^2 < 1 := by
      have h := (lt_of_le_of_lt (le_add_of_nonneg_left hNormalTerm) hBudget)
      rw [hExp] at h
      exact (mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hSt)).1 (by simpa only [mul_one] using h)
    have hV : a*p.2 < 1 := by
      have h := (mul_le_mul_of_nonneg_right hMu hNormalNonneg).trans_lt
        (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity : 0 ≤ η*(s i*p.1)^2)) hBudget)
      have heq : a*d i*((s i)^2/d i*p.2) = (s i)^2*(a*p.2) := by
        field_simp [hDt.ne']
      rw [heq] at h
      exact (mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hSt)).1 (by simpa only [mul_one] using h)
    have hUM : |p.1| < Real.sqrt (1/η) := by
      apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
      rw [sq_abs,Real.sq_sqrt (by positivity : 0 ≤ 1/η),lt_div_iff₀ hη]
      simpa [mul_comm η] using hU
    have hVM : |p.2| < 1/a := by
      rw [abs_of_nonneg hp₂,lt_div_iff₀ ha]
      simpa [mul_comm a] using hV
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_lt (hUM.trans_le (le_max_left _ _)) (hVM.trans_le (le_max_right _ _))
  rcases hb with ⟨h,_⟩ | ⟨h,_⟩
  · exact hClose _ h.2
  · exact hClose _ h.2

/-! The curvature jump at the moving-cap contact threshold. -/

private theorem canonical_reference {rho t w : ℝ} (hRoot : anchorRadialNumerator rho = 0) (hRho : rho ∈ Ioo 0 1)
    (ht : 0 < t) (hCap : capAt rho (t,w) ∈ Ioo 0 1) (hDen : 0 < 1-t*w)
    {y : (ℝ × ℝ) × (ℝ × ℝ)} (hy : y ∈ cappedUnitDirections)
    (hyQ : contactHessian rho (t,w) y = contactInfimum rho (t,w)) :
    let x := scaledDepth t y.1
    0 < x.1 → 0 < capSep rho (t,w,x) →
    let dir := movingJointDirection rho (capAt rho (t,w)) w (t,x)
    (depths (t,x),dir) ∈ cappedUnitDirections ∧
      contactHessian rho (t,w) (depths (t,x),dir) = contactInfimum rho (t,w) := by
  intro x hxR hxSep dir
  have hDepth : depths (t,x) = y.1 := scaledDepth_inverse ht.ne' y.1
  have hFeas : depths (t,x) ∈ depthTriangle 1 := hDepth.symm ▸ hy.1
  have hProduct : capAt rho (t,w)*(1-t*w) = rho := div_mul_cancel₀ _ hDen.ne'
  obtain ⟨hUnit,hVal,hMin⟩ := reduced_moving_exact hCap ht hDen hRho.2
    hProduct hRoot hxR hFeas hxSep
  refine ⟨⟨hFeas,hUnit⟩,le_antisymm ?_ ?_⟩
  · have h := (hMin y.2 hy.2).1
    change contactHessian rho (t,w) (depths (t,x),dir) = _ at hVal
    rw [← hVal] at h
    change contactHessian rho (t,w) (depths (t,x),dir) ≤
      contactHessian rho (t,w) (depths (t,x),y.2) at h
    rw [hDepth] at h ⊢
    exact h.trans_eq hyQ
  · exact csInf_le (hessian_bddBelow hRoot hCap ht) ⟨_,⟨hFeas,hUnit⟩,rfl⟩

/-- Uniform finite-scale volume comparison for every attaining reference on the active side. -/
theorem active_finite_scale_comparison :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let score (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let value (p : ℝ × ℝ) := sInf (score p '' cappedUnitDirections)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    ∃ (W : ℝ → ℝ) (C δ : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧ 0 < δ ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, score p y = value p ∧
          ∀ z ∈ cappedUnitDirections, score p z = value p →
            (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {t d s : ℝ}, 0 < t → t < δ → 0 < d → d < δ → 0 < s → s ≤ d →
        let w := W t-d
        ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ cappedUnitDirections →
          score (t,w) y = value (t,w) →
          let ell := d/s
          let E := branchDisagreementEvent rho w (s^2) y.2 t
          ell*|(volume E).toReal/(t*s^3)-contactProfileMass H D k G (-ell)| ≤ C*(t+d+s) := by
  intro readH rho hRoot score value H D k G
  let a := H*D/(H+D)
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  change 0 < D at hD
  have hH : 0 < H := by unfold H; positivity
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨W,X,C,δ,hW₀,hW,hC,hδ,hContact,hSetup⟩ := active_reference_setup (k := k) hRoot rfl
  let U : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ p.2.1}
  let F := 𝓝[U] (0 : ℝ × ℝ × ℝ)
  let t (p : ℝ × ℝ × ℝ) := p.1
  let d (p : ℝ × ℝ × ℝ) := p.2.1
  let s (p : ℝ × ℝ × ℝ) := p.2.2
  let r (p : ℝ × ℝ × ℝ) := t p+d p+s p
  let w (p : ℝ × ℝ × ℝ) := W (t p)-d p
  let x (p : ℝ × ℝ × ℝ) := X (t p,d p)
  let μ (p : ℝ × ℝ × ℝ) := (movingGradient rho ((t p,w p),x p)).2
  let dir (p : ℝ × ℝ × ℝ) := movingJointDirection rho (capAt rho (t p,w p)) (w p) (t p,x p)
  let E (p : ℝ × ℝ × ℝ) := branchDisagreementEvent rho (w p) ((s p)^2) (dir p) (t p)
  have hP : ∀ᶠ p in F, 0 < t p ∧ 0 < d p ∧ 0 < s p ∧ s p ≤ d p := self_mem_nhdsWithin
  have hF : F ≤ 𝓝 (0 : ℝ × ℝ × ℝ) := nhdsWithin_le_nhds
  have ht : Tendsto t F (𝓝 0) :=
    (show Tendsto t (𝓝 (0 : ℝ × ℝ × ℝ)) (𝓝 0) from continuous_fst.continuousAt).mono_left hF
  have hd : Tendsto d F (𝓝 0) :=
    (show Tendsto d (𝓝 (0 : ℝ × ℝ × ℝ)) (𝓝 0) from
      (continuous_fst.comp continuous_snd).continuousAt).mono_left hF
  have hs : Tendsto s F (𝓝 0) :=
    (show Tendsto s (𝓝 (0 : ℝ × ℝ × ℝ)) (𝓝 0) from
      (continuous_snd.comp continuous_snd).continuousAt).mono_left hF
  have hr : Tendsto r F (𝓝 0) := by
    simpa only [add_zero] using (ht.add hd).add hs
  have hWlim : Tendsto (fun p => W (t p)) F (𝓝 k) := hW₀ ▸ hW.continuousAt.tendsto.comp ht
  have hw : Tendsto w F (𝓝 k) := by simpa only [sub_zero] using hWlim.sub hd
  have hPath := ht.prodMk_nhds hw
  have hSetup' : ∀ᶠ p in F,
      (∃ y ∈ cappedUnitDirections, contactHessian rho (t p,w p) y = contactInfimum rho (t p,w p)) ∧
      ∀ y ∈ cappedUnitDirections, contactHessian rho (t p,w p) y = contactInfimum rho (t p,w p) →
        y.1.2 = 1 ∧ scaledDepth (t p) y.1 = x p ∧
        ‖x p-(k,k)‖ ≤ C*(t p+d p) ∧
        |μ p/d p-2*a| ≤ C*(t p+d p) := by
    filter_upwards [hP,ht.eventually (Iio_mem_nhds hδ),hd.eventually (Iio_mem_nhds hδ)] with p hp hT hD'
    obtain ⟨hExist,hOpt⟩ := hSetup (t p) (d p) hp.1 hT hp.2.1 hD'
    refine ⟨hExist,fun y hy hyQ => ?_⟩
    obtain ⟨hAct,hX,hCenter,hMu⟩ := hOpt y hy hyQ
    refine ⟨hAct,hX,hCenter,?_⟩
    have he : 2*a = 10*anchorScaleCoefficient rho 1*radialCoefficient rho rho 1/
        (5*anchorScaleCoefficient rho 1+radialCoefficient rho rho 1) := by unfold a H D; ring
    change scaledDepth (t p) y.1 = x p at hX
    unfold μ
    rwa [he,← hX]
  have hCenter : ∀ᶠ p in F, ‖x p-(k,k)‖ ≤ C*(t p+d p) := by
    filter_upwards [hSetup'] with p hp
    obtain ⟨y,hy,hyQ⟩ := hp.1
    exact (hp.2 y hy hyQ).2.2.1
  have hx : Tendsto x F (𝓝 (k,k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun p => C*(t p+d p)) (Eventually.of_forall fun _ => norm_nonneg _)
      hCenter ?_
    simpa only [add_zero,mul_zero] using (ht.add hd).const_mul C
  have hMu : ∀ᶠ p in F, |μ p/d p-2*a| ≤ C*(t p+d p) := by
    filter_upwards [hSetup'] with p hp
    obtain ⟨y,hy,hyQ⟩ := hp.1
    exact (hp.2 y hy hyQ).2.2.2
  have hEq : ∀ᶠ p in F, (x p).1 = (x p).2 := by
    filter_upwards [hSetup',hP] with p hp ht'
    obtain ⟨y,hy,hyQ⟩ := hp.1
    obtain ⟨hAct,hX,_,_⟩ := hp.2 y hy hyQ
    have hDepth := scaledDepth_inverse (t := t p) ht'.1.ne' y.1
    rw [hX] at hDepth
    have hh := congrArg Prod.snd hDepth
    rw [hAct] at hh
    change 1-t p*(x p).2+t p*(x p).1 = 1 at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show t p*((x p).1-(x p).2) = 0 by
      linarith only [hh])).resolve_left ht'.1.ne')
  have hc : ∀ᶠ p in F, capAt rho (t p,w p) ∈ Ioo 0 1 ∧ 0 < 1-t p*w p :=
    hPath.eventually (capAt_admissible hRho)
  have hX : ∀ᶠ p in F,
      (depths (t p,x p),dir p) ∈ cappedUnitDirections ∧
        contactHessian rho (t p,w p) (depths (t p,x p),dir p) = contactInfimum rho (t p,w p) := by
    filter_upwards [hP,hSetup',hc,(ht.prodMk_nhds (hw.prodMk_nhds hx)).eventually
      (variable_depth_geometry hRho hk)] with p hp hs' hCap hGeo
    obtain ⟨y,hy,hyQ⟩ := hs'.1
    have hDepth := (hs'.2 y hy hyQ).2.1
    have he := canonical_reference hRoot hRho hp.1 hCap.1 hCap.2 hy hyQ
    dsimp only at he
    rw [hDepth] at he
    exact he hGeo.1 hGeo.2.2
  have hStat : ∀ᶠ p in F, (movingGradient rho ((t p,w p),x p)).1+μ p = 0 := by
    obtain ⟨_,_,_,_,_,_,hKKT⟩ := moving_cap_contact_multiplier hRoot
    filter_upwards [hP,hSetup',hPath.eventually (hKKT 1 zero_lt_one)] with p hp hS hK
    obtain ⟨y,hy,hyQ⟩ := hS.1
    have hDepth := (hS.2 y hy hyQ).2.1
    have hh := (hK hp.1 y hy hyQ).2.2.1
    rw [hDepth] at hh
    unfold μ
    linarith only [hh]
  have hLower : ∀ᶠ p in F, a*d p ≤ μ p := by
    have hlim : Tendsto (fun p => C*(t p+d p)) F (𝓝 0) := by
      simpa only [add_zero,mul_zero] using (ht.add hd).const_mul C
    filter_upwards [hP,hMu,hlim.eventually (Iio_mem_nhds ha)] with p hp hMu hSmall
    exact (le_div_iff₀ hp.2.1).1 (by linarith only [(abs_le.mp hMu).1,hSmall])
  obtain ⟨R₀,hR₀,hSupport⟩ := active_support_bound (w := w) (x := x) (s := s) (d := d)
    ht (hP.mono fun _ h => h.1) hRoot (k := k) rfl hw hX hEq hs
    (hP.mono fun _ h => h.2.2.1) (hP.mono fun _ h => h.2.1) ha hLower
  let R := max R₀ (max (√(1/H)) (1/(2*a)))
  have hR : 0 ≤ R := hR₀.le.trans (le_max_left _ _)
  obtain ⟨Cw,hCw,hWrate⟩ := (hW.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  let K := C+Cw+1
  have hK : 0 ≤ K := by unfold K; positivity
  have hwRate : ∀ᶠ p in F, |w p-k| ≤ K*r p := by
    filter_upwards [hP,ht.eventually hWrate.bound] with p hp hW'
    rw [hW₀,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos hp.1] at hW'
    unfold w
    rw [show W (t p)-d p-k = (W (t p)-k)-d p by ring]
    have h := (abs_sub (W (t p)-k) (d p)).trans (add_le_add hW' (abs_of_pos hp.2.1).le)
    apply h.trans
    unfold K r
    nlinarith only [mul_nonneg hC hp.1.le,mul_nonneg hC hp.2.1.le,mul_nonneg hC hp.2.2.1.le,
      mul_nonneg hCw hp.2.1.le,mul_nonneg hCw hp.2.2.1.le,hp.1,hp.2.2.1]
  obtain ⟨B,ε,hB,hε,hCmp⟩ := actual_reference_angular_volume hRoot (k := k) rfl hR hK (le_max_right _ _)
  have hCmp' : ∀ᶠ p in F, ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ cappedUnitDirections →
      contactHessian rho (t p,w p) y = contactInfimum rho (t p,w p) →
      let ell := d p/s p
      let event := branchDisagreementEvent rho (w p) ((s p)^2) y.2 (t p)
      ell*|(volume event).toReal/(t p*(s p)^3)-contactProfileMass H D k G (-ell)| ≤ B*r p := by
    filter_upwards [hP,hCenter,hMu,hEq,hc,hStat,hX,hSupport,hwRate,hr.eventually (Iio_mem_nhds hε),
      hPath.eventually (moving_cap_contact_observation_independent hRoot)] with
      p hp hCent hM hEq hCap hSt hX hSup hW hSmall hInv
    intro y hy hyQ ell event
    have hScale : C*(t p+d p) ≤ K*r p := by
      have hkr : C ≤ K := by unfold K; linarith
      have hr' : t p+d p ≤ r p := by unfold r; linarith only [hp.2.2.1]
      exact mul_le_mul hkr hr' (by linarith only [hp.1,hp.2.1]) hK
    have hS (q : ℝ × ℝ) (b : ℝ) (hb : (activeDepthChart (x p) (s p) (d p) q,b) ∈ E p) :
        ‖q‖ ≤ R := (hSup q b hb).le.trans (le_max_left _ _)
    have h := hCmp hp.1 hp.2.2.1 hp.2.1 hp.2.2.2 hSmall hW (hCent.trans hScale)
      hEq hCap.1 hCap.2 hSt (hM.trans hScale) hX.1 hX.2 hS
    obtain ⟨_,hAxis,_⟩ := hInv hp.1 (depths (t p,x p),dir p) hX.1 hX.2 y hy hyQ
    have hEvent : event = E p := by
      rcases hAxis with hDir | hDir
      · unfold event E
        rw [hDir]
      · unfold event E
        rw [hDir]
        have hGate := contactSamples_neg (normalizeCost 1 0 ((t p)^5) (capAt rho (t p,w p)))
          (dir p) (contactInfimum rho (t p,w p)+(s p)^2*(t p)^2)
        change contactSamples (contactHessian rho (t p,w p)) (-dir p) _ =
          contactSamples (contactHessian rho (t p,w p)) (dir p) _ at hGate
        unfold branchDisagreementEvent
        dsimp only
        rw [hGate]
    rw [hEvent]
    have hRewrite : ell*((volume (E p)).toReal/(t p*(s p)^3)-contactProfileMass H D k G (-ell)) =
        d p*(volume (E p)).toReal/(t p*(s p)^4)-ell*contactProfileMass H D k G (-ell) := by
      unfold ell
      field_simp [hp.1.ne',hp.2.2.1.ne']
    have hℓ : 0 < ell := div_pos hp.2.1 hp.2.2.1
    calc
      _ = |ell*((volume (E p)).toReal/(t p*(s p)^3)-contactProfileMass H D k G (-ell))| := by
        rw [abs_mul,abs_of_pos hℓ]
      _ ≤ _ := by rw [hRewrite]; exact h
  have he := eventually_nhdsWithin_iff.mp hCmp'
  obtain ⟨δ',hδ',hBall⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨W,B,δ',hW₀,hW,hB,hδ',?_,?_⟩
  · exact hContact
  intro t₀ d₀ s₀ ht₀ htt hd₀ hdd hs₀ hsd
  have hball : (t₀,d₀,s₀) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) δ' := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos ht₀,abs_of_pos hd₀,abs_of_pos hs₀]
    exact max_lt htt (max_lt hdd (hsd.trans_lt hdd))
  intro w₀ y hy hyQ
  exact hBall (t₀,d₀,s₀) hball ⟨ht₀,hd₀,hs₀,hsd⟩ hy hyQ

/-- Uniform finite-scale angular comparison on the centered relative-rate range. -/
theorem centered_finite_scale_comparison :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let score (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let value (p : ℝ × ℝ) := sInf (score p '' cappedUnitDirections)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    ∃ (W : ℝ → ℝ) (C δ : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧ 0 < δ ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, score p y = value p ∧
          ∀ z ∈ cappedUnitDirections, score p z = value p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {t s w : ℝ}, 0 < t → t < δ → 0 < s → s < δ → |w-k| < δ →
        let L := (w-W t)/s;
        -1 ≤ L → ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ cappedUnitDirections →
          score (t,w) y = value (t,w) →
          let E := branchDisagreementEvent rho w (s^2) y.2 t;
          |(volume E).toReal/(t*s^3)-contactProfileMass H D k G L| ≤ C*(t+s+|w-k|) := by
  classical
  intro readH rho hRoot score value H D k G
  let a := H*D/(H+D)
  obtain ⟨hRho,_,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  obtain ⟨W,C,hW₀,hW,hC,hRef⟩ := centered_reference_rates (k := k) hRoot rfl
  obtain ⟨V,B,hV₀,_,hV,hB,hVRef,hFace⟩ := moving_cap_contact_face_rate hRoot
  have hContact : ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
        ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
          z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1) := hRef.mono (fun _ hp ht => by
    obtain ⟨y,hy,hyQ,hz⟩ := hp ht
    exact ⟨y,hy,hyQ,fun z hz' hzQ => ⟨(hz z hz' hzQ).1,(hz z hz' hzQ).2.1⟩⟩)
  have hCut : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 → (p.2 ≤ V p.1 ↔ p.2 ≤ W p.1) := by
    filter_upwards [hContact,hVRef] with p h₁ h₂
    intro ht
    obtain ⟨y,hy,hyQ,hWCut⟩ := h₁ ht
    obtain ⟨_,_,_,hVCut⟩ := h₂ ht
    exact (hVCut y hy hyQ).2.symm.trans (hWCut y hy hyQ).2
  change V 0 = k at hV₀
  have hVlim : Tendsto V (𝓝[>] 0) (𝓝 k) := by
    rw [← hV₀]
    exact hV.continuousAt.continuousWithinAt
  have hWlim : Tendsto W (𝓝[>] 0) (𝓝 k) := by
    rw [← hW₀]
    exact hW.continuousAt.continuousWithinAt
  have hEq := eventually_nhdsWithin_iff.mp (nearby_lower_cuts_eq hVlim hWlim hCut)
  let U : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.2 ∧ -1 ≤ (p.2.1-W p.1)/p.2.2}
  let F := 𝓝[U] ((0,k,0) : ℝ × ℝ × ℝ)
  let t : ℝ × ℝ × ℝ → ℝ := Prod.fst
  let w (p : ℝ × ℝ × ℝ) := p.2.1
  let s (p : ℝ × ℝ × ℝ) := p.2.2
  let L (p : ℝ × ℝ × ℝ) := (w p-W (t p))/s p
  let r (p : ℝ × ℝ × ℝ) := t p+s p+|w p-k|
  have hP : ∀ᶠ p in F, 0 < t p ∧ 0 < s p ∧ -1 ≤ L p := self_mem_nhdsWithin
  have hF : F ≤ 𝓝 ((0,k,0) : ℝ × ℝ × ℝ) := nhdsWithin_le_nhds
  have ht : Tendsto t F (𝓝 0) :=
    (show Tendsto t (𝓝 ((0,k,0) : ℝ × ℝ × ℝ)) (𝓝 0) from continuous_fst.continuousAt).mono_left hF
  have hw : Tendsto w F (𝓝 k) :=
    (show Tendsto w (𝓝 ((0,k,0) : ℝ × ℝ × ℝ)) (𝓝 k) from
      (continuous_fst.comp continuous_snd).continuousAt).mono_left hF
  have hs : Tendsto s F (𝓝 0) :=
    (show Tendsto s (𝓝 ((0,k,0) : ℝ × ℝ × ℝ)) (𝓝 0) from
      (continuous_snd.comp continuous_snd).continuousAt).mono_left hF
  have hr : Tendsto r F (𝓝 0) := by
    simpa only [sub_self,abs_zero,add_zero] using (ht.add hs).add ((hw.sub_const k).abs)
  have hPath := ht.prodMk_nhds hw
  let Attains (p : ℝ × ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
    y ∈ cappedUnitDirections ∧ contactHessian rho (t p,w p) y = contactInfimum rho (t p,w p)
  let y (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
    if h : ∃ y, Attains p y then h.choose else ((0,0),(0,0))
  have hY : ∀ᶠ p in F, Attains p (y p) := by
    filter_upwards [hP,hPath.eventually hContact] with p hp hC'
    have he : ∃ y, Attains p y := by
      obtain ⟨z,hz,hzQ,_⟩ := hC' hp.1
      exact ⟨z,hz,hzQ⟩
    simpa only [y,dite_eq_left he] using he.choose_spec
  let x (p : ℝ × ℝ × ℝ) := scaledDepth (t p) (y p).1
  let g (p : ℝ × ℝ × ℝ) := movingGradient rho ((t p,w p),x p)
  let d (p : ℝ × ℝ × ℝ) := max 0 (W (t p)-w p)
  let K := C+B
  have hK : 0 ≤ K := add_nonneg hC hB
  have hCenter : ∀ᶠ p in F, ‖x p-(k,k)‖ ≤ C*(t p+|w p-k|) ∧
      (g p).1+(g p).2 = 0 ∧ (g p).2*((x p).2-(x p).1) = 0 ∧
      |(g p).2-2*a*d p| ≤ C*(t p+|w p-k|)*d p := by
    filter_upwards [hP,hY,hPath.eventually hRef] with p hp hy href
    obtain ⟨_,_,_,h⟩ := href hp.1
    obtain ⟨_,_,hX,hStat,hComp,hMu⟩ := h (y p) hy.1 hy.2
    refine ⟨hX,hStat,hComp,?_⟩
    simpa only [show 2*a = 10*anchorScaleCoefficient rho 1*D/(5*anchorScaleCoefficient rho 1+D) by
      dsimp [a,H]; ring] using hMu
  have hx : Tendsto x F (𝓝 (k,k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun p => C*(t p+|w p-k|)) (Eventually.of_forall fun _ => norm_nonneg _)
      (hCenter.mono fun _ h => h.1) ?_
    simpa only [sub_self,abs_zero,add_zero,mul_zero] using
      (ht.add ((hw.sub_const k).abs)).const_mul C
  have hc : ∀ᶠ p in F, capAt rho (t p,w p) ∈ Ioo 0 1 ∧ 0 < 1-t p*w p :=
    hPath.eventually (capAt_admissible hRho)
  let dir (p : ℝ × ℝ × ℝ) := movingJointDirection rho (capAt rho (t p,w p)) (w p) (t p,x p)
  have hX : ∀ᶠ p in F, Attains p (depths (t p,x p),dir p) := by
    filter_upwards [hP,hY,hc,(ht.prodMk_nhds (hw.prodMk_nhds hx)).eventually
      (variable_depth_geometry hRho hk)] with p hp hy hCap hGeo
    exact canonical_reference hRoot hRho hp.1 hCap.1 hCap.2 hy.1 hy.2 hGeo.1 hGeo.2.2
  obtain ⟨R₀,hR₀,hSupport⟩ := uniform_variable_scaled_depth_support ht (hP.mono fun _ hp => hp.1)
    hRoot (k := k) rfl hw hX hs (hP.mono fun _ hp => hp.2.1)
  let R := max R₀ (max (√(1/H)) (√(1/D)))
  have hR : 0 ≤ R := hR₀.le.trans (le_max_left _ _)
  obtain ⟨A,ε,hA,hε,hComp⟩ := centered_reference_angular_volume hRoot (k := k) rfl hR hK
    (le_max_right _ _)
  have hEst : ∀ᶠ p in F, ∀ {z}, Attains p z →
      |(volume (branchDisagreementEvent rho (w p) ((s p)^2) z.2 (t p))).toReal/
        (t p*(s p)^3)-contactProfileMass H D k G (L p)| ≤ A*r p := by
    filter_upwards [hP,hY,hX,hCenter,hc,hSupport,hPath.eventually hFace,ht.eventually hEq,
      hr.eventually (Iio_mem_nhds hε),hPath.eventually (moving_cap_contact_observation_independent hRoot)]
      with p hp hy hX hRef hCap hSup hFace hEq hSmall hInv
    intro z hz
    obtain ⟨ht',hs',hL⟩ := hp
    have hSmall' : r p < ε := hSmall
    have hr' : t p+|w p-k| ≤ r p := by dsimp [r]; linarith
    have hNonneg : 0 ≤ t p+|w p-k| := add_nonneg ht'.le (abs_nonneg _)
    have hRate₁ : C*(t p+|w p-k|) ≤ K*r p :=
      mul_le_mul (le_add_of_nonneg_right hB) hr' hNonneg hK
    have hRate₂ : B*(t p+|w p-k|) ≤ K*r p :=
      mul_le_mul (le_add_of_nonneg_left hC) hr' hNonneg hK
    have hScale (q : ℝ) : max 0 q/s p = max 0 (q/s p) := by
      rw [← zero_div (s p), max_div_div_right hs'.le, zero_div]
    have hSet : d p/s p = max 0 (-L p) := by
      dsimp [d,L]
      rw [hScale, ← neg_div,neg_sub]
    have hLimited : d p/s p ≤ 1 := by
      rw [hSet]
      exact max_le zero_le_one (by linarith only [hL])
    have hMu : |(g p).2/s p-2*a*max 0 (-L p)| ≤ K*r p := by
      rw [← hSet, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hs']
      calc
        _ ≤ (C*(t p+|w p-k|)*d p)/s p := div_le_div_of_nonneg_right hRef.2.2.2 hs'.le
        _ = (C*(t p+|w p-k|))*(d p/s p) := by ring
        _ ≤ _ := (mul_le_of_le_one_right (mul_nonneg hC hNonneg) hLimited).trans hRate₁
    have hf := hFace ht' (y p) hy.1 hy.2
    change |((x p).2-(x p).1)-max 0 (w p-V (t p))| ≤
      B*(t p+|w p-k|)*max 0 (w p-V (t p)) at hf
    rw [hEq ht'] at hf
    have hFace' : |((x p).2-(x p).1)/s p-max 0 (L p)| ≤ K*r p*max 0 (L p) := by
      have h := div_le_div_of_nonneg_right hf hs'.le
      rw [← show |(((x p).2-(x p).1)-max 0 (w p-W (t p)))/s p| =
        |((x p).2-(x p).1)-max 0 (w p-W (t p))|/s p by rw [abs_div,abs_of_pos hs'],
        sub_div] at h
      simp only [mul_div_assoc, hScale] at h
      exact h.trans (mul_le_mul_of_nonneg_right hRate₂ (le_max_left _ _))
    have h := hComp ht' hs' hSmall' (hRef.1.trans hRate₁) hFace' hCap.1 hCap.2
      hRef.2.1 hRef.2.2.1 hMu hX.1 hX.2
      (fun u b hu => (hSup u b hu).le.trans (le_max_left _ _))
    obtain ⟨_,hAxis,_⟩ := hInv ht' (depths (t p,x p),dir p) hX.1 hX.2 z hz.1 hz.2
    have hEvent : branchDisagreementEvent rho (w p) ((s p)^2) z.2 (t p) =
        branchDisagreementEvent rho (w p) ((s p)^2) (dir p) (t p) := by
      rcases hAxis with hDir | hDir
      · rw [hDir]
      · rw [hDir]
        have hGate := contactSamples_neg (normalizeCost 1 0 ((t p)^5) (capAt rho (t p,w p)))
          (dir p) (contactInfimum rho (t p,w p)+(s p)^2*(t p)^2)
        change contactSamples (contactHessian rho (t p,w p)) (-dir p) _ =
          contactSamples (contactHessian rho (t p,w p)) (dir p) _ at hGate
        unfold branchDisagreementEvent
        dsimp only
        rw [hGate]
    rwa [hEvent]
  obtain ⟨δ,hδ,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hEst)
  refine ⟨W,A,δ,hW₀,hW,hA,hδ,hContact,?_⟩
  intro t₀ s₀ w₀ ht₀ htd hs₀ hsd hwd L₀ hL y₀ hy₀ hVal
  have hp : (t₀,w₀,s₀) ∈ Metric.ball ((0,k,0) : ℝ × ℝ × ℝ) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,
      sub_zero,sub_zero,abs_of_pos ht₀,abs_of_pos hs₀]
    exact max_lt htd (max_lt hwd hsd)
  exact hBall (t₀,w₀,s₀) hp ⟨ht₀,hs₀,hL⟩ ⟨hy₀,hVal⟩

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
