/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Quantitative comparison between active moving-cap disagreement volume and the tilted contact profile. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveQuintic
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

open ContactBranchActiveLimit

open private cap_rotation_derivative_on_sample from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry

open Set Filter MeasureTheory Topology
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap ContactProfile ContactCurve ContactJointDirection ContactRegularity
open ContactSublevelVolume ContactOptimizerInvariantLaw ContactBranchDisagreementVolume
open ContactSignedDensity ContactDeficit ContactSlope
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
open ContactBranchDisagreementCoefficient ContactBranchSmallExcess
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry

open MovingCapWeakGap.ContactMultiplier
open ContactBranchJointLimit ContactBranchVariableGeometry

open private active_chart_order from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit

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

open Set Filter Topology
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction MovingCapWeakGap.ContactCurve

open private contact_branch_values local_division_bound from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature

private theorem active_reference_setup :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho k : ℝ}, anchorRadialNumerator rho = 0 →
      k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹) →
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ) (C δ : ℝ),
      W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧ 0 < δ ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p → (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ t d : ℝ, 0 < t → t < δ → 0 < d → d < δ →
        let w := W t - d
        (∃ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w)) ∧
        ∀ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w) →
          y.1.2 = 1 ∧ scaledDepth t y.1 = x (t,d) ∧
          ‖x (t,d)-(k,k)‖ ≤ C*(t+d) ∧
          |(movingGradient rho ((t,w),scaledDepth t y.1)).2/d -
            10*anchorScaleCoefficient rho 1*radialCoefficient rho rho 1 /
              (5*anchorScaleCoefficient rho 1+radialCoefficient rho rho 1)| ≤ C*(t+d) := by
  intro readH rho k hRoot hkDef H Q
  obtain ⟨s,a,W,hs0,hs,ha0,ha,hW0,hW,hStat,hAct,hZero,hCommon,hOpt⟩ :=
    contact_branch_values hRoot hkDef
  obtain ⟨hrho,hA,_,hD,hk,_,hDiag,hAt,_⟩ := moving_stationary_branch hRoot hkDef
  let p (u : ℝ × ℝ) := (u.1,W u.1-u.2)
  let lift (u : ℝ × ℝ) := (p u, (a (p u), a (p u)))
  let M (u : ℝ × ℝ) := (movingGradient rho (lift u)).2
  have hp0 : p (0,0) = (0,k) := by simp [p,hW0]
  have hp : ContDiffAt ℝ 2 p (0,0) :=
    contDiffAt_fst.prodMk ((hW.comp (0,0) contDiffAt_fst).sub contDiffAt_snd)
  have hap : ContDiffAt ℝ 2 (a ∘ p) (0,0) := by
    apply ContDiffAt.comp (0,0) _ hp
    rwa [hp0]
  have hlift0 : lift (0,0) = ((0,k),(k,k)) := by simp [lift,hp0,ha0]
  have hlift : ContDiffAt ℝ 2 lift (0,0) := hp.prodMk (hap.prodMk hap)
  have hM : ContDiffAt ℝ 2 M (0,0) := by
    have hg := moving_gradient_smooth (w := k) (q := k) hrho hk.ne'
    have hg' : ContDiffAt ℝ 2 (movingGradient rho) (lift (0,0)) := hlift0.symm ▸ hg
    exact (hg'.comp (0,0) hlift).snd
  have hLine : Tendsto (fun t : ℝ => (t,W t)) (𝓝 0) (𝓝 (0,k)) := by
    simpa only [hW0,id_eq] using (continuousAt_id.prodMk hW.continuousAt).tendsto
  have hM0 : ∀ᶠ t in 𝓝 0, M (t,0) = 0 := by
    filter_upwards [hCommon, hLine.eventually hStat] with t hEq hGrad
    have hL : lift (t,0) = ((t,W t),s (t,W t)) := by
      simp only [lift,p,sub_zero,hEq]
    exact congrArg Prod.snd (by simpa only [hL] using hGrad :
      movingGradient rho (lift (t,0)) = 0)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let v : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let DG := fderiv ℝ (movingGradient rho) v
  have hG : HasFDerivAt (movingGradient rho) DG v :=
    (moving_gradient_smooth (w := k) (q := k) hrho hk.ne').differentiableAt (by norm_num) |>.hasFDerivAt
  let line (d : ℝ) : ℝ × ℝ := (0,k-d)
  have hline : HasDerivAt line (0,-1) 0 := by
    refine (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ?_
    convert (hasDerivAt_const (0:ℝ) k).sub (hasDerivAt_id (0:ℝ)) using 1 <;> simp [Pi.sub_def]
  have hline0 : line 0 = (0,k) := by simp [line]
  let q' := fderiv ℝ a (0,k) (0,-1)
  have haq : HasDerivAt (a ∘ line) q' 0 := by
    have hda := ha.differentiableAt (by norm_num)
    have hda' : HasFDerivAt a (fderiv ℝ a (0,k)) (line 0) := hline0.symm ▸ hda.hasFDerivAt
    exact hda'.comp_hasDerivAt 0 hline
  let path (d : ℝ) := (line d,(a (line d),a (line d)))
  have hpath0 : path 0 = v := by simp [path,hline0,ha0,v]
  have hpath : HasDerivAt path ((0,-1),(q',q')) 0 :=
    hline.prodMk (haq.prodMk haq)
  have hpure : DG ((0,-1),(0,0)) = (0,2*D) := by
    let purePath (d : ℝ) := (line d,(k,k))
    have hPurePath : HasDerivAt purePath ((0,-1),(0,0)) 0 :=
      hline.prodMk (hasDerivAt_const (0:ℝ) (k,k))
    have hPure0 : purePath 0 = v := by simp [purePath,hline0,v]
    have hP := (hPure0.symm ▸ hG : HasFDerivAt (movingGradient rho) DG (purePath 0)).comp_hasDerivAt 0 hPurePath
    have hQ : HasDerivAt (movingGradient rho ∘ purePath) (0,2*D) 0 := by
      have hEq : movingGradient rho ∘ purePath =
        (fun d : ℝ => (2*A*k-3*leadingGap rho 1/k^4,2*D*d)) := by
        funext d
        change movingGradient rho ((0,k-d),(k,k)) = _
        rw [hAt]
        simp [A,D]
      rw [hEq]
      exact (hasDerivAt_const (0:ℝ) _).prodMk (by simpa using (hasDerivAt_id (0:ℝ)).const_mul (2*D))
    exact hP.unique hQ
  have hdiag : DG ((0,0),(q',q')) = (10*A*q',2*D*q') := by
    have hp := congrArg (fun (g : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) => g (q',q')) hDiag
    change DG ((0,0),(q',q')) = _
    have hpp : DG ((0,0),(q',q')) = diagonalMap (10*A) (2*D) (q',q') := hp
    rw [hpp]
    rfl
  have hGval : DG ((0,-1),(q',q')) = (10*A*q',2*D+2*D*q') := by
    have hx : (((0,-1),(q',q')) : (ℝ × ℝ) × (ℝ × ℝ)) =
      ((0,-1),(0,0)) + ((0,0),(q',q')) := by ext <;> simp
    rw [hx,map_add,hpure,hdiag]
    ext <;> simp
  have hder := (hpath0.symm ▸ hG : HasFDerivAt (movingGradient rho) DG (path 0)).comp_hasDerivAt 0 hpath
  rw [hGval] at hder
  have hstat : (fun d : ℝ => ((movingGradient rho ∘ path) d).1 +
      ((movingGradient rho ∘ path) d).2) =ᶠ[𝓝 0] (fun _ => 0) := by
    have hL := hline.continuousAt.tendsto
    rw [hline0] at hL
    filter_upwards [hL.eventually hAct] with d hd
    exact hd
  have hder1 : HasDerivAt (fun d => ((movingGradient rho ∘ path) d).1) (10*A*q') 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hder
  have hder2 : HasDerivAt (fun d => ((movingGradient rho ∘ path) d).2) (2*D+2*D*q') 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hder
  have hsum := hder1.add hder2
  have heq : 10*A*q'+(2*D+2*D*q') = 0 :=
    hsum.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hstat)
  have hcoef : 2*D+2*D*q' = 10*A*D/(5*A+D) := by
    have hpos : 0 < 5*A+D := by dsimp [A,D]; positivity
    apply (eq_div_iff hpos.ne').2
    linear_combination D * heq
  have hderLine : HasDerivAt (fun d : ℝ => M (0,d)) (2*D+2*D*q') 0 := by
    simpa [M,lift,p,path,line,hW0,Function.comp_def] using hder2
  have he : HasDerivAt (fun d : ℝ => ((0,d):ℝ × ℝ)) (0,1) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
  have hderM : fderiv ℝ M (0,0) (0,1) = 10*A*D/(5*A+D) := by
    have h := (hM.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 he
    exact (h.unique hderLine).trans hcoef
  obtain ⟨C,δ,hC,hδ,hBound⟩ := local_division_bound hM hM0
  rw [hderM] at hBound
  have hOpt' : ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0),
    0 < u.1 → (∃ y ∈ cappedUnitDirections, H (p u) y = Q (p u)) ∧
      ∀ y ∈ cappedUnitDirections, H (p u) y = Q (p u) →
        (y.1.2 = 1 ↔ (p u).2 ≤ W (p u).1) ∧
          scaledDepth u.1 y.1 =
            if (p u).2 ≤ W (p u).1 then (a (p u),a (p u)) else s (p u) := by
    have hP : Tendsto p (𝓝 (0,0)) (𝓝 (0,k)) := hp0 ▸ hp.continuousAt.tendsto
    filter_upwards [hP.eventually hOpt] with u hu ht
    obtain ⟨y,hy,hyQ,hu⟩ := hu ht
    exact ⟨⟨y,hy,hyQ⟩,fun z hz hzQ => ⟨(hu z hz hzQ).1,(hu z hz hzQ).2.1⟩⟩
  obtain ⟨r,hr,hbox⟩ := Metric.eventually_nhds_iff_ball.mp hOpt'
  let x (u : ℝ × ℝ) := (a (p u),a (p u))
  have hx : ContDiffAt ℝ 2 x (0,0) := hap.prodMk hap
  have hx0 : x (0,0) = (k,k) := by simp [x,hp0,ha0]
  obtain ⟨L,hL,hB⟩ := (hx.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  obtain ⟨r',hr',hLoc⟩ := Metric.eventually_nhds_iff_ball.mp hB.bound
  have hδ' : 0 < min (min δ r) r' := lt_min (lt_min hδ hr) hr'
  refine ⟨W,x,C+L,min (min δ r) r',hW0,hW,add_nonneg hC hL,hδ',?_,?_⟩
  · filter_upwards [hOpt] with p hp ht
    obtain ⟨y,hy,hyQ,hz⟩ := hp ht
    exact ⟨y,hy,hyQ,fun z hz₁ hz₂ => (hz z hz₁ hz₂).1⟩
  intro t d ht htd hd hdd
  have htd' := htd.trans_le (min_le_left (min δ r) r')
  have hdd' := hdd.trans_le (min_le_left (min δ r) r')
  have htr := htd'.trans_le (min_le_right δ r)
  have hdr := hdd'.trans_le (min_le_right δ r)
  have hmem : (t,d) ∈ Metric.ball ((0,0):ℝ × ℝ) r := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
      abs_of_pos ht,abs_of_pos hd,max_lt_iff]
    exact ⟨htr,hdr⟩
  obtain ⟨hExist,hRef⟩ := hbox (t,d) hmem ht
  refine ⟨hExist,?_⟩
  intro y hy hyQ
  have hCut : W t-d ≤ W t := sub_le_self _ hd.le
  obtain ⟨hAtCut,hDepth⟩ := hRef y hy hyQ
  rw [ite_eq_left hCut] at hDepth
  refine ⟨hAtCut.mpr hCut,hDepth,?_,?_⟩
  · have hmem' : (t,d) ∈ Metric.ball ((0,0):ℝ × ℝ) r' := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
        abs_of_pos ht,abs_of_pos hd,max_lt_iff]
      exact ⟨htd.trans_le (min_le_right (min δ r) r'),hdd.trans_le (min_le_right (min δ r) r')⟩
    have h := hLoc (t,d) hmem'
    rw [hx0] at h
    have hN : ‖((t,d) : ℝ × ℝ)-(0,0)‖ ≤ t+d := by
      rw [show ((0,0) : ℝ × ℝ) = 0 from rfl, sub_zero, Prod.norm_def,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hd, max_le_iff]
      exact ⟨le_add_of_nonneg_right hd.le,le_add_of_nonneg_left ht.le⟩
    exact h.trans ((mul_le_mul_of_nonneg_left hN hL).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity)))
  rw [hDepth]
  have hBound' := hBound t d (by simpa [abs_of_pos ht] using htd'.trans_le (min_le_left δ r))
    hd (hdd'.trans_le (min_le_left δ r))
  have hb := hBound'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (by positivity : 0 ≤ |t|+d))
  simpa [M,lift,p,A,D,abs_of_pos ht] using hb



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

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
open ContactBranchActiveLimit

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

open Filter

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

open Set
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile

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



open private eigenvalueGap from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume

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

open ContactBranchUniformProfile ContactProfileActiveQuintic



private def scaledMixedEntry (rho : ℝ) (p : CapRotation) : ℝ :=
  scaledRotatedMixed rho p.2.1 (p.1,p.2.2)
private theorem cap_rotation_smooth {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 2 (scaledMixedEntry rho) (0,k,(k,k),(k,k)) := by
  let p₀ : Param := (0,k,k,k)
  let o : CapRotation := (0,k,(k,k),(k,k))
  obtain ⟨_,hS,hSpos,hE⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk
  have hM : ContDiffAt ℝ 3 (capMix rho) p₀ := moving_joint_mixed_smooth hRho hk
  have hSep : ContDiffAt ℝ 3 (capSep rho) p₀ := hS
  have hGain : ContDiffAt ℝ 3 (capGain rho) p₀ := hE
  have hScale : ContDiffAt ℝ 3 (fun p : Param => p.1) p₀ := by fun_prop
  have hGap : ContDiffAt ℝ 3 (axisGap rho) p₀ := by
    unfold axisGap
    exact hSep.add ((hScale.pow 4).mul hGain)
  have hGapPos : 0 < axisGap rho p₀ := by simpa [axisGap,capSep,p₀] using hSpos
  have hLenArg : 0 < (p₀.1^2*capMix rho p₀)^2+(axisGap rho p₀)^2 := by
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hGapPos)
  have hLen : ContDiffAt ℝ 3 (axisLength rho) p₀ := by
    unfold axisLength
    exact ((((hScale.pow 2).mul hM).pow 2).add (hGap.pow 2)).sqrt hLenArg.ne'
  have hLenPos : 0 < axisLength rho p₀ := Real.sqrt_pos.2 hLenArg
  have hU : ContDiffAt ℝ 3 (axisScaledMean rho) p₀ := by
    unfold axisScaledMean
    exact hM.neg.div hLen hLenPos.ne'
  have hV : ContDiffAt ℝ 3 (axisGapCoord rho) p₀ := hGap.div hLen hLenPos.ne'
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  have hRef : ContDiffAt ℝ 3 ref o := by unfold ref; fun_prop
  have hSample : ContDiffAt ℝ 3 sample o := by unfold sample; fun_prop
  have hRefU := hU.comp o hRef
  have hRefV := hV.comp o hRef
  have hSampleSep := hSep.comp o hSample
  have hSampleM := hM.comp o hSample
  have ht : ContDiffAt ℝ 3 (fun p : CapRotation => p.1) o := by fun_prop
  have hRot : ContDiffAt ℝ 3 (scaledMixedEntry rho) o :=
    ((hSampleSep.neg.mul hRefU).mul hRefV).add
      (hSampleM.mul ((((ht.pow 2).mul hRefU).pow 2).sub (hRefV.pow 2)))
  exact hRot.of_le (by norm_num)

private theorem rotation_rate {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ (t w : ℝ) (ref z : ℝ × ℝ),
        (t,w,ref,ref) ∈ Metric.ball o R →
        (t,w,ref,z) ∈ Metric.ball o R →
        ∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, z-ref = s • u →
          |(scaledMixedEntry rho (t,w,ref,z)-scaledMixedEntry rho (t,w,ref,ref))/s -
            2*radialCoefficient rho rho 1*k*u.2| ≤
              C*max ‖((t,w,ref,ref) : CapRotation)-o‖ ‖((t,w,ref,z) : CapRotation)-o‖*‖u‖ := by
  intro o
  obtain ⟨C,R,hC,hR,hB⟩ := two_point_rate (cap_rotation_smooth hRho hk.ne')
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
  change fderiv ℝ (scaledMixedEntry rho) o delta = _ at hDer
  rw [hDer] at hLine
  rw [show (scaledMixedEntry rho (t,w,ref,z)-scaledMixedEntry rho (t,w,ref,ref))/s -
      2*radialCoefficient rho rho 1*k*u.2 =
      (scaledMixedEntry rho (t,w,ref,z)-scaledMixedEntry rho (t,w,ref,ref) -
       s*(2*radialCoefficient rho rho 1*k*u.2))/s by field_simp [hs.ne']]
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  simpa only [mul_assoc, mul_comm ‖u‖ s] using hLine

open Set MeasureTheory

private theorem strip_width {B a ell x z₁ z₂ eta : ℝ} (ha : 0 < a)
    (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂)
    (h₁ : |B*x^2+2*a*z₁+a*(z₁/ell)^2-1| ≤ eta)
    (h₂ : |B*x^2+2*a*z₂+a*(z₂/ell)^2-1| ≤ eta) :
    z₂-z₁ ≤ eta/a := by
  have hsq : a*(z₁/ell)^2 ≤ a*(z₂/ell)^2 := by
    simpa only [div_pow, ← mul_div_assoc] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hz₁ hz 2) ha.le) (sq_nonneg ell)
  rw [le_div_iff₀ ha]
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, hsq]

private theorem strip_area {B a ell eta : ℝ} (hB : 0 < B) (ha : 0 < a) (hη : 0 ≤ eta)
    (hη₁ : eta ≤ 1) :
    (volume.prod volume) {p : ℝ × ℝ |
      0 ≤ p.2 ∧ |B*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
      ≤ ENNReal.ofReal (eta/a) * ENNReal.ofReal (2*√(2/B)) := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |B*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
  let R := √(2/B)
  have hS : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | |B*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
      have hcont : Continuous (fun p : ℝ × ℝ => |B*p.1^2+2*a*p.2+a*(p.2/ell)^2-1|) := by
        fun_prop
      exact measurableSet_le hcont.measurable measurable_const
  have hbox (p : ℝ × ℝ) (hp : p ∈ S) : p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc 0 (1/a) := by
    have hE := (abs_le.mp hp.2).2
    have hx : p.1^2 ≤ 2/B := by
      rw [le_div_iff₀ hB]
      nlinarith only [hE,hη₁,mul_nonneg ha.le hp.1,mul_nonneg ha.le (sq_nonneg (p.2/ell))]
    have hR : |p.1| ≤ R := (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rwa [sq_abs])
    refine ⟨abs_le.mp hR, hp.1, ?_⟩
    rw [le_div_iff₀ ha]
    nlinarith only [hE,hη₁,mul_nonneg hB.le (sq_nonneg p.1),mul_nonneg ha.le (sq_nonneg (p.2/ell))]
  rw [show {p : ℝ × ℝ | _} = S by rfl, Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ x : ℝ, (Icc (-R) R).indicator (fun _ => ENNReal.ofReal (eta/a)) x := by
      apply lintegral_mono
      intro x
      let F := (Prod.mk x) ⁻¹' S
      change volume F ≤ _
      by_cases hn : F.Nonempty
      · obtain ⟨z, hz⟩ := hn
        rw [indicator_of_mem (hbox (x,z) hz).1]
        have hb : BddBelow F := ⟨0, fun y hy => (hbox (x,y) hy).2.1⟩
        have hsub : F ⊆ Icc (sInf F) (sInf F+eta/a) := by
          intro y hy
          refine ⟨csInf_le hb hy, ?_⟩
          apply sub_le_iff_le_add.mp
          apply le_csInf ⟨z,hz⟩
          intro v hv
          by_cases h : v ≤ y
          · exact (by
              have := strip_width (B := B) (a := a) (ell := ell) (x := x) ha
                (hbox (x,v) hv).2.1 h hv.2 hy.2
              linarith only [this] : y-eta/a ≤ v)
          · have hηa := div_nonneg hη ha.le
            linarith only [lt_of_not_ge h,hηa]
        have hmeasure := measure_mono (μ := (volume : Measure ℝ)) hsub
        rwa [Real.volume_Icc, add_sub_cancel_left] at hmeasure
      · rw [show F = ∅ from Set.not_nonempty_iff_eq_empty.mp hn, measure_empty]
        exact bot_le
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
      congr 2
      ring

open scoped ENNReal

private theorem actual_strip_area {H D ell eta : ℝ} (hH : 0 < H) (hD : 0 < D) (hη : 0 ≤ eta) (hη₁ : eta ≤ 1) :
    let a := H*D/(H+D)
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ |
      0 ≤ p.2 ∧ |H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2-1| ≤ eta}
      ≤ ENNReal.ofReal (eta/a) * ENNReal.ofReal (2*√(2/(H+D))) := by
  intro a
  let V : Measure ℝ := volume
  let W : Measure (ℝ × ℝ) := V.prod V
  let m := D/(H+D)
  let transform (p : ℝ × ℝ) := (p.1+m*(p.2/ell),p.2)
  have hV : ∀ c : ℝ, V.map (fun x => x+c) = V := map_add_right_eq_self V
  have hSwap : MeasurePreserving Prod.swap W W := Measure.measurePreserving_swap
  have hShear : MeasurePreserving (fun p : ℝ × ℝ => (p.1,p.2+m*(p.1/ell))) W W :=
    MeasurePreserving.skew_product (g := fun z x => x+m*(z/ell)) (MeasurePreserving.id V)
      (by fun_prop) (Filter.Eventually.of_forall fun z => hV _)
  have hTrans : MeasurePreserving transform W W := hSwap.comp (hShear.comp hSwap)
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |(H+D)*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
  have hS : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | |(H+D)*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
      exact measurableSet_le (by fun_prop) measurable_const
  have hEnergy (u z : ℝ) : (H+D)*(u+m*(z/ell))^2+2*a*z+a*(z/ell)^2 =
      H*u^2+D*(u+z/ell)^2+2*a*z := by
    dsimp [m,a]
    field_simp [(add_pos hH hD).ne']
    ring
  have hPre : transform ⁻¹' S = {p : ℝ × ℝ |
      0 ≤ p.2 ∧ |H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2-1| ≤ eta} := by
    ext p
    change (0 ≤ p.2 ∧ |(H+D)*(p.1+m*(p.2/ell))^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta) ↔ _
    rw [hEnergy]
    rfl
  rw [← hPre]
  change W (transform ⁻¹' S) ≤ _
  rw [← Measure.map_apply hTrans.measurable hS, hTrans.map_eq]
  exact strip_area (add_pos hH hD) (by dsimp [a]; positivity) hη hη₁

private theorem strip_comparison {μ : Measure (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {box strip : Set (ℝ × ℝ)}
    {r B : ℝ} (hBox : MeasurableSet box) (hStrip : MeasurableSet strip)
    (hBoxFin : μ box < ⊤) (hStripFin : μ strip < ⊤)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hf : Integrable f μ) (hg : Integrable g μ)
    (hZero : ∀ p ∉ box, f p = g p)
    (hFar : ∀ p ∈ box, p ∉ strip → |f p-g p| ≤ r)
    (hNear : ∀ p ∈ box, p ∈ strip → |f p-g p| ≤ B) :
    |(∫ p, f p ∂μ)-(∫ p, g p ∂μ)| ≤ r*(μ box).toReal+B*(μ strip).toReal := by
  let e := fun p => f p-g p
  have he : Integrable e μ := hf.sub hg
  have hRepr : (∫ p, e p ∂μ) = ∫ p in box, e p ∂μ := by
    rw [← integral_indicator hBox]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ box
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      exact sub_eq_zero.mpr (hZero p hp)
  have hSplit : (∫ p in box, e p ∂μ) =
      (∫ p in box \ strip, e p ∂μ) + ∫ p in box ∩ strip, e p ∂μ := by
    have hd : Disjoint (box \ strip) (box ∩ strip) := by
      refine Set.disjoint_left.mpr ?_
      exact fun p hp hq => hp.2 hq.2
    have hU : box \ strip ∪ (box ∩ strip) = box := by
      ext p
      simp only [mem_union,Set.mem_sdiff,mem_inter_iff]
      tauto
    rw [← setIntegral_union hd (hBox.inter hStrip) he.integrableOn he.integrableOn, hU]
  have hFarFin : μ (box \ strip) < ⊤ := (measure_mono sdiff_subset).trans_lt hBoxFin
  have hNearFin : μ (box ∩ strip) < ⊤ := (measure_mono inter_subset_right).trans_lt hStripFin
  rw [← integral_sub hf hg]
  change |(∫ p, e p ∂μ)| ≤ _
  rw [hRepr,hSplit]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · have hb := norm_setIntegral_le_of_norm_le_const (f := e) hFarFin
      (fun p hp => by simpa only [Real.norm_eq_abs, e] using hFar p hp.1 hp.2)
    have hm : (μ (box \ strip)).toReal ≤ (μ box).toReal :=
      ENNReal.toReal_mono hBoxFin.ne (measure_mono sdiff_subset)
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hm hr)
  · have hb := norm_setIntegral_le_of_norm_le_const (f := e) hNearFin
      (fun p hp => by simpa only [Real.norm_eq_abs, e] using hNear p hp.1 hp.2)
    have hm : (μ (box ∩ strip)).toReal ≤ (μ strip).toReal :=
      ENNReal.toReal_mono hStripFin.ne (measure_mono inter_subset_right)
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hm hB)

open MeasureTheory
open ContactBranchDisagreementCoefficient ReflectedQuadraticSlice

private theorem positive_slice_rate {a d c t s : ℝ}
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t) (hs : 0 < s)
    (hK : 0 ≤ d*a+t^2*c^2-t^2*a^2)
    (hBound : t^2*((2*d*a+4*t^2*c^2)/(d^2+4*t^4*c^2)) < 1)
    (hRat : 0 ≤ 1-2*a*t^2/(√(d^2+4*t^4*c^2)+d)) :
    |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) - 4*|c|/(d*s)| ≤
      (4*|c|/s)*(a*t^2/d^2+2*t^4*c^2/d^3) := by
  let U := √(d^2+4*t^4*c^2)
  let u := 2*a*t^2/(U+d)
  let v := √(1-u)
  let m := 4*|c|/s
  have hU : d ≤ U := by
    calc
      d = √(d^2) := (Real.sqrt_sq hd.le).symm
      _ ≤ U := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hUp := hd.trans_le hU
  have hm : 0 ≤ m := by unfold m; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  change 0 ≤ 1-u at hRat
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv1 : v ≤ 1 := by
    unfold v
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by linarith only [hu]⟩
  have hroot : v^2 = 1-u := Real.sq_sqrt hRat
  have hpart : 1-v ≤ u := by
    have h := mul_le_mul_of_nonneg_left hv1 hv
    nlinarith only [h,hroot]
  have hId : (U-d)*(U+d) = 4*t^4*c^2 := by
    have hSq : U^2 = d^2+4*t^4*c^2 := Real.sq_sqrt (by positivity)
    nlinarith only [hSq]
  have hU2 : 2*d ≤ U+d := by linarith only [hU]
  have hdiff : U-d ≤ 2*t^4*c^2/d := by
    apply (le_div_iff₀ hd).mpr
    have hp := mul_le_mul_of_nonneg_left hU2 (sub_nonneg.mpr hU)
    nlinarith only [hp,hId]
  have hub : u ≤ a*t^2/d := by
    calc
      u ≤ (2*a*t^2)/(2*d) := by
        unfold u
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hU2
      _ = _ := by field_simp [hd.ne']
  have hwidth := explicit_width ha hd ht hK hBound hRat
  rw [← div_div,hwidth]
  rw [show 4*|c|/U*v/s = m*(v/U) by unfold m; ring,
    show 4*|c|/(d*s) = m*(1/d) by unfold m; ring, ← mul_sub, abs_mul,
    abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  have hVU : v/U ≤ 1/d := by
    calc
      v/U ≤ 1/U := div_le_div_of_nonneg_right hv1 hUp.le
      _ ≤ 1/d := one_div_le_one_div_of_le hd hU
  rw [abs_of_nonpos (sub_nonpos.mpr hVU), neg_sub]
  calc
    1/d-v/U = (1-v)/U + (U-d)/(U*d) := by field_simp [hd.ne',hUp.ne']; ring
    _ ≤ u/d+(U-d)/d^2 := by
      apply add_le_add
      · calc
          (1-v)/U ≤ u/U := div_le_div_of_nonneg_right hpart hUp.le
          _ ≤ u/d := div_le_div_of_nonneg_left hu hd hU
      · apply div_le_div_of_nonneg_left (sub_nonneg.mpr hU) (sq_pos_of_pos hd)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hU hd.le
    _ ≤ (a*t^2/d)/d+(2*t^4*c^2/d)/d^2 :=
      add_le_add (div_le_div_of_nonneg_right hub hd.le)
        (div_le_div_of_nonneg_right hdiff (sq_nonneg d))
    _ = _ := by rw [div_div,div_div]; ring

private theorem positive_slice_rate_small {a d c t s : ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 0 < t) (hs : 0 < s)
    (haSmall : 4*t^2*a ≤ d) :
    |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) - 4*|c|/(d*s)| ≤
      (4*|c|/s)*(a*t^2/d^2+2*t^4*c^2/d^3) := by
  apply positive_slice_rate ha hd ht hs
  · have h : t^2*a ≤ d := by linarith only [haSmall, mul_nonneg (sq_nonneg t) ha.le]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) ha.le, mul_nonneg (sq_nonneg t) (sq_nonneg c)]
  · rw [show t^2*((2*d*a+4*t^2*c^2)/(d^2+4*t^4*c^2)) =
        (2*d*(t^2*a)+4*t^4*c^2)/(d^2+4*t^4*c^2) by ring]
    apply (div_lt_one (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left haSmall hd.le, sq_pos_of_pos hd]
  · have hU : d ≤ √(d^2+4*t^4*c^2) :=
      calc
        d = √(d^2) := (Real.sqrt_sq hd.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have h : 2*a*t^2 ≤ √(d^2+4*t^4*c^2)+d := by
      linarith only [haSmall,hU,hd,mul_nonneg (sq_nonneg t) ha.le]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).2 h)

open Set in
private theorem negative_slice_empty {a d c t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (h : a ≤ -(t^2*c^2/d)) :
    quadraticSliceDisagreement a d c t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hBoth := both_quadratic_ge_negative_margin (b := b) hd ht h
  simp only [quadraticSliceDisagreement,mem_union,Set.mem_sdiff,mem_ofPred_eq] at hb
  exact hb.elim (fun h => hBoth.1.not_gt h.1.2) (fun h => hBoth.2.not_gt h.1.2)

private theorem slice_ratio_error {c m d G s M η : ℝ} (hG : 0 < G) (hs : 0 < s) (hd : G/2 ≤ d)
    (hM : |m| ≤ M) (hMix : |c/s-m| ≤ η) (hSep : |d-G| ≤ η) :
    |4*|c|/(d*s)-4*|m|/G| ≤ (8/G+8*M/G^2)*η := by
  have hdPos := (half_pos hG).trans_le hd
  have hMixAbs : abs (abs c / abs s - abs m) ≤ η := by
    rw [← abs_div]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans hMix
  have hRewrite : 4*|c|/(d*s)-4*|m|/G =
      4*(|c/s|-|m|)/d+4 * |m| * (G-d)/(d*G) := by
    rw [abs_div,abs_of_pos hs]
    field_simp [hG.ne',hs.ne',hdPos.ne']
    ring
  have hη : 0 ≤ η := (abs_nonneg _).trans hMix
  have hM0 : 0 ≤ M := (abs_nonneg m).trans hM
  rw [hRewrite]
  apply (abs_add_le ..).trans
  simp only [abs_div, abs_of_pos hdPos, abs_of_pos (mul_pos hdPos hG), abs_mul,
    abs_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), abs_sub_comm G d]
  calc
    _ ≤ (4*η)/(G/2)+(4*M*η)/(G/2*G) := by
      apply add_le_add
      · calc
          _ ≤ (4*η)/d := by gcongr
          _ ≤ (4*η)/(G/2) := by gcongr
      · calc
          _ ≤ (4*M*η)/(d*G) := by gcongr
          _ ≤ (4*M*η)/(G/2*G) := by gcongr
    _ = _ := by field_simp [hG.ne']; ring

open ContactBranchJointLimit in
private theorem far_slice_error {a d c t s E m η M B G : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hG : 0 < G) (hd : G/2 ≤ d)
    (hMass : |a/s^2-(1-E)| ≤ η)
    (hMix : |c/s-m| ≤ η) (hSep : |d-G| ≤ η)
    (hM : |m| ≤ M) (hB : |c| ≤ B*s)
    (hCut : 4*t^2*a ≤ d)
    (hFar : η + t^2*B^2/d < |E-1|) :
    |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) -
      (if E < 1 then 4*|m|/G else 0)| ≤
      (4*|c|/s)*(max 0 a*t^2/d^2+2*t^4*c^2/d^3)+(8/G+8*M/G^2)*η := by
  have hdPos := (half_pos hG).trans_le hd
  have hη : 0 ≤ η := (abs_nonneg _).trans hMass
  have hNonneg : 0 ≤ t^2*B^2/d := by positivity
  by_cases hE : E < 1
  · rw [ite_eq_left hE]
    have hleft : η < 1-E := by
      rw [abs_of_neg (sub_neg.mpr hE),neg_sub] at hFar
      linarith only [hFar,hNonneg]
    have ha : 0 < a := by
      have hh : 0 < a/s^2 := by linarith only [hleft,(abs_le.mp hMass).1]
      exact (div_pos_iff_of_pos_right (sq_pos_of_pos hs)).mp hh
    rw [max_eq_right ha.le]
    have h1 := positive_slice_rate_small (c := c) ha hdPos ht hs hCut
    have h2 := slice_ratio_error hG hs hd hM hMix hSep
    calc
      _ ≤ |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) -
          4*|c|/(d*s)| + |4*|c|/(d*s)-4*|m|/G| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h1 h2
  · have hE' := le_of_not_gt hE
    rw [abs_of_nonneg (sub_nonneg.mpr hE')] at hFar
    have haDiv : a/s^2 ≤ -(t^2*B^2/d) := by linarith only [hFar,(abs_le.mp hMass).2]
    have ha : a ≤ -(t^2*c^2/d) := by
      have hB0 : 0 ≤ B*s := (abs_nonneg _).trans hB
      have hc2 : c^2 ≤ (B*s)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hB 2
      have hSq : t^2*c^2/d ≤ t^2*(B*s)^2/d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 (sq_nonneg t)) hdPos.le
      have hTop := (div_le_iff₀ (sq_pos_of_pos hs)).mp haDiv
      apply hTop.trans
      rw [show -(t^2*B^2/d)*s^2 = -(t^2*(B*s)^2/d) by ring]
      exact neg_le_neg hSq
    rw [ite_eq_right hE,negative_slice_empty hdPos ht.le ha]
    simp only [measure_empty, ENNReal.toReal_zero, zero_div, sub_zero, abs_zero]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
    positivity

private theorem uniform_far_slice_error {a d c t s E m η M B A G : ℝ}
    (ht : 0 < t) (hs : 0 < s) (ht₁ : t ≤ 1) (hs₁ : s ≤ 1)
    (hG : 0 < G) (hd : G/2 ≤ d) (hA : 0 ≤ A) (htη : t^2 ≤ η)
    (hMass : |a/s^2-(1-E)| ≤ η)
    (hMix : |c/s-m| ≤ η) (hSep : |d-G| ≤ η)
    (hM : |m| ≤ M) (hB : |c| ≤ B*s)
    (hMargin : a ≤ A*s^2) (hSmall : 8*A*η ≤ G)
    (hFar : (1+2*B^2/G)*η < |E-1|) :
    |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) -
      (if E < 1 then 4*|m|/G else 0)| ≤
      (4*B*(A/(G/2)^2+2*B^2/(G/2)^3)+8/G+8*M/G^2)*η := by
  have hdPos := (half_pos hG).trans_le hd
  have hη : 0 ≤ η := (sq_nonneg t).trans htη
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg c).trans hB) hs
  have hs₂ : s^2 ≤ 1 := by nlinarith only [hs.le,hs₁,mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  have ht₂ : t^2 ≤ 1 := by nlinarith only [ht.le,ht₁,mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have htS : t^2*s^2 ≤ η := (mul_le_of_le_one_right (sq_nonneg _) hs₂).trans htη
  have hSq : t^4*s^2 ≤ η := by
    rw [show t^4*s^2 = (t^2*s^2)*t^2 by ring]
    exact (mul_le_of_le_one_right (by positivity) ht₂).trans htS
  have hMax : max 0 a ≤ A*s^2 := max_le (by positivity) hMargin
  have hCut : 4*t^2*a ≤ d := by
    have hh := mul_le_mul_of_nonneg_left hMargin (show 0 ≤ 4*t^2 by positivity)
    have hh₂ := mul_le_mul_of_nonneg_left htS (show 0 ≤ 4*A by positivity)
    nlinarith only [hh,hh₂,hSmall,hd]
  have hFar' : η+t^2*B^2/d < |E-1| := by
    apply lt_of_le_of_lt _ hFar
    have hRat : t^2*B^2/d ≤ η*B^2/(G/2) := by gcongr
    rw [show (1+2*B^2/G)*η = η+η*B^2/(G/2) by field_simp [hG.ne']]
    exact add_le_add_right hRat _
  have hC2 : c^2 ≤ (B*s)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have hWidth := far_slice_error ht hs hG hd hMass hMix hSep hM hB hCut hFar'
  have hNorm : 4*|c|/s ≤ 4*B := by
    rw [div_le_iff₀ hs]
    nlinarith only [hB]
  have hLeft : max 0 a*t^2/d^2 ≤ A*η/(G/2)^2 := by
    calc
      _ ≤ (A*s^2)*t^2/d^2 := by gcongr
      _ = A*(t^2*s^2)/d^2 := by ring
      _ ≤ _ := by gcongr
  have hRight : 2*t^4*c^2/d^3 ≤ 2*B^2*η/(G/2)^3 := by
    calc
      _ ≤ 2*t^4*(B*s)^2/d^3 := by gcongr
      _ = 2*B^2*(t^4*s^2)/d^3 := by ring
      _ ≤ _ := by gcongr
  apply hWidth.trans
  calc
    _ ≤ (4*B)*(A*η/(G/2)^2+2*B^2*η/(G/2)^3)+(8/G+8*M/G^2)*η :=
      add_le_add_left (mul_le_mul hNorm (add_le_add hLeft hRight) (by positivity) (by positivity)) _
    _ = _ := by ring
private theorem compare_angular_integrals {H D ell t s η B A G M : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G)
    (ht : 0 < t) (hs : 0 < s) (ht₁ : t ≤ 1) (hs₁ : s ≤ 1)
    (htη : t^2 ≤ η) (hSmall : 8*A*η ≤ G)
    (hStrip : (1+2*B^2/G)*η ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {box : Set (ℝ × ℝ)} (hBox : MeasurableSet box) (hBoxFin : volume box < ⊤)
    {f m margin sep mix : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) :
    let a := H*D/(H+D)
    let E (p : ℝ × ℝ) := H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2
    let g (p : ℝ × ℝ) := if 0 ≤ p.2 ∧ E p < 1 then 4*|m p|/G else 0
    Integrable g volume →
    (∀ p ∉ box, f p = g p) →
    (∀ p ∈ box, p.2 < 0 → f p = 0) →
    (∀ p ∈ box, 0 ≤ p.2 →
      f p = (volume (quadraticSliceDisagreement (margin p) (sep p) (mix p) t)).toReal/(t*s) ∧
      G/2 ≤ sep p ∧ |margin p/s^2-(1-E p)| ≤ η ∧ |mix p/s-m p| ≤ η ∧ |sep p-G| ≤ η ∧
      |m p| ≤ M ∧ |mix p| ≤ B*s ∧ margin p ≤ A*s^2) →
    let C := 4*B*(A/(G/2)^2+2*B^2/(G/2)^3)+8/G+8*M/G^2
    |(∫ p, f p)-(∫ p, g p)| ≤
      (C*(volume box).toReal+(16*B/G+4*M/G)*((1+2*B^2/G)/a)*(2*√(2/(H+D))))*η := by
  intro a E g hg hz hNeg hDat C
  let width := (1+2*B^2/G)*η
  let strip : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |E p-1| ≤ width}
  have hη : 0 ≤ η := (sq_nonneg t).trans htη
  have ha : 0 < a := by dsimp [a]; positivity
  have hWidth : 0 ≤ width := by dsimp [width]; positivity
  have hsₘ : MeasurableSet strip := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | |E p-1| ≤ width}
      have hE : Measurable (fun p => |E p-1|) := by unfold E; fun_prop
      exact measurableSet_le hE measurable_const
  have hS : volume strip ≤ ENNReal.ofReal (width/a) * ENNReal.ofReal (2*√(2/(H+D))) :=
    actual_strip_area (ell := ell) hH hD hWidth hStrip
  have hSFin : volume strip < ⊤ :=
    hS.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hStripR : (volume strip).toReal ≤ (width/a)*(2*√(2/(H+D))) := by
    have h := ENNReal.toReal_mono (ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) hS
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hWidth ha.le),
      ENNReal.toReal_ofReal (show 0 ≤ 2*√(2/(H+D)) by positivity)] using h
  have hFar (p : ℝ × ℝ) (hp : p ∈ box) (hout : p ∉ strip) : |f p-g p| ≤ C*η := by
    by_cases hz' : 0 ≤ p.2
    · obtain ⟨hF,hd,hMargin,hMix,hSep,hm,hc,ha'⟩ := hDat p hp hz'
      have hb : width < |E p-1| := by
        apply lt_of_not_ge
        exact fun h => hout ⟨hz',h⟩
      have h := uniform_far_slice_error ht hs ht₁ hs₁ hG hd hA htη hMargin hMix hSep
        hm hc ha' hSmall hb
      simpa [hF,g,hz',C] using h
    · rw [hNeg p hp (lt_of_not_ge hz')]
      simp [g,hz']
      positivity
  have hNear (p : ℝ × ℝ) (hp : p ∈ box) (hin : p ∈ strip) : |f p-g p| ≤ 16*B/G+4*M/G := by
    obtain ⟨hF,hd,_,_,_,hm,hc,_⟩ := hDat p hp hin.1
    have hNorm := (normalized_slice_uniform_bound (a := margin p) ht hs hG hd hc).2
    have hFn : 0 ≤ f p := by rw [hF]; positivity
    have hFB : |f p| ≤ 16*B/G := by rw [abs_of_nonneg hFn,hF]; exact hNorm
    have hGB : |g p| ≤ 4*M/G := by
      unfold g
      split
      · rw [abs_of_nonneg (by positivity)]
        gcongr
      · simp only [abs_zero]
        positivity
    exact (abs_sub _ _).trans (add_le_add hFB hGB)
  have h := strip_comparison hBox hsₘ hBoxFin hSFin (show 0 ≤ C*η by unfold C; positivity)
    (show 0 ≤ 16*B/G+4*M/G by positivity) hf hg hz hFar hNear
  refine h.trans ?_
  calc
    _ ≤ (C*η)*(volume box).toReal+(16*B/G+4*M/G)*((width/a)*(2*√(2/(H+D)))) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hStripR (by positivity)) _
    _ = _ := by unfold width; ring

open Filter MeasureTheory Set
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open ContactCurve ContactProfile ContactBranchActiveLimit ContactBranchVariableGeometry
open ContactBranchDisagreementVolume ContactBranchDisagreementCoefficient ContactBranchJointLimit ContactBranchJointGeometry
open ContactSignedDensity ContactDeficit ContactJointDirection

open private active_depth_eq_shift active_chart_order from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit

private theorem chart_scaled_shift {s d R : ℝ} (hs : 0 < s) (hd : 0 < d) (hsd : s ≤ d)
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

private theorem chart_proximity {t w s d R K k r : ℝ} {x p : ℝ × ℝ}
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

private theorem chart_coefficients {rho k R K : ℝ} (hRoot : anchorRadialNumerator rho = 0)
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

open Set Filter MeasureTheory
open ContactBranchUniformProfile

open private contactProfileIntegral weighted_profile_change_of_variables from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile

private theorem active_model_integral {H D k G ell : ℝ} (hD : 0 ≤ D) (hk : 0 ≤ k) (hl : 0 < ell) :
    let a := H*D/(H+D)
    ell*contactProfileMass H D k G (-ell) =
      ∫ p : ℝ × ℝ, if 0 ≤ p.2 ∧ H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1
        then 4*|(2*D*k)*(p.1+p.2/ell)|/G else 0 := by
  intro a
  let f (p : ℝ × ℝ) := if 0 ≤ p.2 ∧ H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1
    then |p.1+p.2/ell| else 0
  unfold contactProfileMass contactProfileIntegral
  simp only [neg_neg,max_eq_right hl.le,max_eq_left (neg_nonpos.mpr hl.le),sub_nonpos]
  rw [mul_left_comm ell, weighted_profile_change_of_variables hl]
  change (8*D*k/G)*(∫ p, f p) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  dsimp only [f]
  split_ifs
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*D*k)]
    ring
  · ring

private theorem active_model_integrable {H D a ell K G : ℝ} (hH : 0 < H) (hD : 0 < D) (ha : 0 < a)
    (hl : 1 ≤ ell) :
    let R := max (Real.sqrt (1/H)) (1/(2*a))
    let f (p : ℝ × ℝ) := if 0 ≤ p.2 ∧ H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1
      then 4*|K*(p.1+p.2/ell)|/G else 0
    Integrable f volume ∧ ∀ p, R ≤ ‖p‖ → f p = 0 := by
  intro R f
  let A : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1}
  have hA : MeasurableSet A := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1}
      exact measurableSet_lt (by fun_prop) measurable_const
  have hSupp (p : ℝ × ℝ) (hp : p ∈ A) : ‖p‖ < R := by
    have hH' : H*p.1^2 < 1 := by
      linarith only [hp.2,mul_nonneg hD.le (sq_nonneg (p.1+p.2/ell)),mul_nonneg (show 0 ≤ 2*a by positivity) hp.1]
    have ha' : 2*a*p.2 < 1 := by
      linarith only [hp.2,mul_nonneg hD.le (sq_nonneg (p.1+p.2/ell)),mul_nonneg hH.le (sq_nonneg p.1)]
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff,abs_of_nonneg hp.1]
    apply And.intro
    · apply lt_of_lt_of_le _ (le_max_left _ _)
      rw [Real.lt_sqrt (abs_nonneg _),sq_abs,lt_div_iff₀ hH]
      simpa only [mul_comm] using hH'
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      rw [lt_div_iff₀ (show 0 < 2*a by positivity)]
      simpa only [mul_comm] using ha'
  have h0 (p : ℝ × ℝ) (hp : R ≤ ‖p‖) : f p = 0 :=
    ite_eq_right (fun h => hp.not_gt (hSupp p h))
  refine ⟨?_,h0⟩
  let box := Metric.ball (0 : ℝ × ℝ) R
  let C := 8 * |K| * R / |G|
  have hBox : MeasurableSet box := Metric.isOpen_ball.measurableSet
  have hFin : volume box ≠ ⊤ := measure_ball_ne_top
  have hI : Integrable (box.indicator (fun _ => C)) volume :=
    (integrableOn_const hFin).integrable_indicator hBox
  have hF : Measurable f := Measurable.ite hA (by fun_prop) measurable_const
  apply hI.mono' hF.aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ A
  · have hpR := hSupp p hp
    have hp' : p ∈ box := by simpa [box,Metric.mem_ball] using hpR
    rw [indicator_of_mem hp',show f p = 4*|K*(p.1+p.2/ell)|/G from ite_eq_left hp,
      Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_mul]
    simp only [abs_mul,abs_abs]
    have hP₁ : |p.1| ≤ R := (norm_fst_le p).trans hpR.le
    have hP₂ : |p.2| ≤ R := (norm_snd_le p).trans hpR.le
    have hL := zero_lt_one.trans_le hl
    have hQ : |p.2/ell| ≤ R := by
      rw [abs_div,abs_of_pos hL]
      exact (div_le_self (abs_nonneg _) hl).trans hP₂
    have hQP := (abs_add_le p.1 (p.2/ell)).trans (add_le_add hP₁ hQ)
    calc
      _ ≤ 4 * (|K| * (R+R)) / |G| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQP (abs_nonneg K)) (by norm_num)) (abs_nonneg _)
      _ = _ := by unfold C; ring
  · have hEq : f p = 0 := ite_eq_right hp
    rw [hEq,norm_zero]
    apply indicator_nonneg
    intro p' _
    unfold C
    have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans (le_max_left _ _)
    positivity

open ContactBranchActiveLimit ContactBranchJointLimit ContactBranchDisagreementVolume
open ContactBranchDisagreementCoefficient ReflectedQuadraticSlice ContactBranchUniformProfile
open ContactBranchVariableGeometry ContactBranchJointGeometry
open ContactCurve ContactProfile ContactJointDirection ContactSignedDensity ContactSublevelVolume
open QuarticDepthInfima ContactDeficit WeightedCappedLimit ContactRegularity ContactSlope ContactBranchSmallExcess

open private active_volume_eq_integral active_chart_order from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit

private theorem active_integral_on_support {t s d R B : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hd : 0 < d) (x : ℝ × ℝ)
    {E : Set ((ℝ × ℝ) × ℝ)} (hE : MeasurableSet E)
    (hSupp : ∀ p b, (activeDepthChart x s d p,b) ∈ E → ‖p‖ ≤ R) :
    let box := Metric.closedBall (0 : ℝ × ℝ) R
    let S (p : ℝ × ℝ) := (volume : Measure ℝ) (Prod.mk (activeDepthChart x s d p) ⁻¹' E)
    let f (p : ℝ × ℝ) := (S p).toReal/(t*s)
    (∀ p, ‖p‖ ≤ R → S p < ⊤ ∧ f p ≤ B) →
    Integrable f volume ∧
    (∀ p ∉ box, f p = 0) ∧
    d*(volume E).toReal/(t*s^4) = ∫ p, f p := by
  intro box S f hBnd
  have hbiff (p : ℝ × ℝ) : p ∈ box ↔ ‖p‖ ≤ R := by simp [box,Metric.mem_closedBall]
  have hEmpty (p : ℝ × ℝ) (hp : p ∉ box) :
      Prod.mk (activeDepthChart x s d p) ⁻¹' E = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hp ((hbiff p).2 (hSupp p b hb))
  have hZero (p : ℝ × ℝ) (hp : p ∉ box) : f p = 0 := by
    simp [f,S,hEmpty p hp]
  have hAll (p : ℝ × ℝ) : S p < ⊤ := by
    by_cases hp : p ∈ box
    · exact (hBnd p ((hbiff p).1 hp)).1
    · simp [S,hEmpty p hp]
  have hMeas : Measurable f := by
    have hSection : Measurable (fun z : ℝ × ℝ => (volume : Measure ℝ) (Prod.mk z ⁻¹' E)) :=
      measurable_measure_prodMk_left hE
    have hChart : Measurable (activeDepthChart x s d) := by unfold activeDepthChart; fun_prop
    exact (hSection.comp hChart).ennreal_toReal.div_const _
  have hBox : MeasurableSet box := (Metric.isClosed_closedBall : IsClosed box).measurableSet
  have hBoxFin : volume box ≠ ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top.ne
  have hId : Integrable (box.indicator (fun _ => B)) volume :=
    (integrableOn_const hBoxFin).integrable_indicator hBox
  refine ⟨hId.mono' hMeas.aestronglyMeasurable ?_, hZero, ?_⟩
  · refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ box
    · rw [indicator_of_mem hp,Real.norm_eq_abs,abs_of_nonneg (by unfold f; positivity)]
      exact (hBnd p ((hbiff p).1 hp)).2
    · simp [hZero p hp, indicator_of_notMem hp]
  · apply active_volume_eq_integral hE _ ht hs hd
    refine Eventually.of_forall fun z => ?_
    let p : ℝ × ℝ := ((z.1-x.1)/s,(z.2-x.2-(z.1-x.1))*d/s^2)
    have hEq : activeDepthChart x s d p = z := by
      apply Prod.ext <;> dsimp [activeDepthChart,p] <;>
        field_simp [hs.ne',hd.ne'] <;> ring
    have h := hAll p
    change (volume : Measure ℝ) (Prod.mk (activeDepthChart x s d p) ⁻¹' E) < ⊤ at h
    rwa [hEq] at h

private theorem actual_reference_angular_volume {rho k R K : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hR : 0 ≤ R) (hK : 0 ≤ K) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    max (Real.sqrt (1/H)) (1/(2*a)) ≤ R →
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {t w s d : ℝ} {x : ℝ × ℝ},
      0 < t → 0 < s → 0 < d → s ≤ d → t+d+s < δ →
      |w-k| ≤ K*(t+d+s) → ‖x-(k,k)‖ ≤ K*(t+d+s) → x.1 = x.2 →
      capAt rho (t,w) ∈ Ioo 0 1 → 0 < 1-t*w →
      let μ := (movingGradient rho ((t,w),x)).2
      (movingGradient rho ((t,w),x)).1+μ = 0 →
      |μ/d-2*a| ≤ K*(t+d+s) →
      let dir := movingJointDirection rho (capAt rho (t,w)) w (t,x)
      let E := branchDisagreementEvent rho w (s^2) dir t
      (depths (t,x),dir) ∈ cappedUnitDirections →
      contactHessian rho (t,w) (depths (t,x),dir) = contactInfimum rho (t,w) →
      (∀ p b, (activeDepthChart x s d p,b) ∈ E → ‖p‖ ≤ R) →
      |d*(volume E).toReal/(t*s^4)-(d/s)*contactProfileMass H D k G (-(d/s))| ≤ C*(t+d+s) := by
  intro H D a G hModelR
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch hRoot hkDef
  change 0 < D at hD
  have hH : 0 < H := by unfold H; positivity
  have ha : 0 < a := by unfold a; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hP
  obtain ⟨C₁,δ₁,hC₁,hδ₁,hRates⟩ := chart_coefficients hRoot hkDef hR hK
  obtain ⟨R₂,hR₂,hGeo⟩ := Metric.eventually_nhds_iff_ball.mp (variable_depth_geometry hRho hk)
  let L := 1+K+2*R
  have hL : 0 < L := by unfold L; linarith only [hK,hR]
  let M := |2*D*k| * (2*R)
  let B := M+1
  let κ := 1+2*B^2/G
  have hM : 0 ≤ M := by unfold M; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hκ : 0 < κ := by unfold κ; positivity
  let C₂ := C₁+1
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  let r₂ := min (G/16) (min 1 (1/κ))
  have hr₂ : 0 < r₂ := lt_min (by positivity) (lt_min zero_lt_one (one_div_pos.2 hκ))
  let box := Metric.closedBall (0 : ℝ × ℝ) R
  have hBox : MeasurableSet box := (Metric.isClosed_closedBall : IsClosed box).measurableSet
  have hBoxFin : volume box < ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top
  let C₃ := 4*B*(2/(G/2)^2+2*B^2/(G/2)^3)+8/G+8*M/G^2
  let C₄ := (C₃*(volume box).toReal+(16*B/G+4*M/G)*(κ/a)*(2*√(2/(H+D))))
  have hC₄ : 0 ≤ C₄ := by unfold C₄ C₃; positivity
  refine ⟨C₄*C₂,min δ₁ (min 1 (min (R₂/L) (r₂/C₂))),
    by positivity, lt_min hδ₁ (lt_min zero_lt_one (lt_min (div_pos hR₂ hL) (div_pos hr₂ hC₂))),?_⟩
  intro t w s d x ht hs hd hsd hδ hw hx hxEq hCap hDen μ hStat hMu dir E hDir hOpt hSupp
  let r := t+d+s
  have hr : 0 ≤ r := by unfold r; positivity
  let η := C₂*r
  have hδ₁' : r < δ₁ := hδ.trans_le (min_le_left _ _)
  have hRsmall : L*r < R₂ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).1 (hδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hηr : η ≤ r₂ := by
    unfold η
    rw [mul_comm]
    apply le_of_lt
    exact (lt_div_iff₀ hC₂).1
      (hδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hη₁ : η ≤ 1 := hηr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηG : η ≤ G/16 := hηr.trans (min_le_left _ _)
  have hηκ : κ*η ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hκ).1 (hηr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htR : t ≤ r := by unfold r; linarith only [hd,hs]
  have hsR : s ≤ r := by unfold r; linarith only [hd,ht]
  have hr₁ : r ≤ 1 := hδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₁ := htR.trans hr₁
  have hs₁ := hsR.trans hr₁
  have htη : t^2 ≤ η := by
    calc
      t^2 ≤ t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
      _ ≤ r := htR
      _ ≤ η := by unfold η C₂; nlinarith only [mul_nonneg hC₁ hr]
  let ell := d/s
  have hEll : 1 ≤ ell := (le_div_iff₀ hs).2 (by simpa using hsd)
  have hInv (b : ℝ) : s/d*b = b/ell := by unfold ell; field_simp [hs.ne',hd.ne']
  let Z := activeDepthChart x s d
  let F (p : ℝ × ℝ) := H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2
  let m (p : ℝ × ℝ) := (2*D*k)*(p.1+p.2/ell)
  let margin (p : ℝ × ℝ) := s^2-normalizedReferenceExcess rho w (t,x,Z p)
  let sep (p : ℝ × ℝ) := rotatedSeparation rho w (t,x,Z p)
  let mix (p : ℝ × ℝ) := scaledRotatedMixed rho w (t,x,Z p)
  let S (p : ℝ × ℝ) := (volume : Measure ℝ) (Prod.mk (Z p) ⁻¹' E)
  let f (p : ℝ × ℝ) := (S p).toReal/(t*s)
  let g (p : ℝ × ℝ) := if 0 ≤ p.2 ∧ F p < 1 then 4*|m p|/G else 0
  have hbiff (p : ℝ × ℝ) : p ∈ box ↔ ‖p‖ ≤ R := by simp [box,Metric.mem_closedBall]
  have hGeoAt (z : ℝ × ℝ) (hz : ‖(((t,w),z) : (ℝ × ℝ) × (ℝ × ℝ))-((0,k),(k,k))‖ ≤ L*r) :
      0 < z.1 ∧ t*(z.1+z.2) < 1 ∧ 0 < capSep rho (t,w,z) := by
    apply hGeo (t,w,z)
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(t-0,w-k,z-(k,k))‖ < R₂
    rw [Prod.norm_def,Prod.norm_def]
    change ‖((t-0,w-k),z-(k,k))‖ ≤ _ at hz
    rw [Prod.norm_def,Prod.norm_def] at hz
    obtain ⟨hu,hv⟩ := max_le_iff.mp hz
    obtain ⟨ht',hw'⟩ := max_le_iff.mp hu
    exact (max_le ht' (max_le hw' hv)).trans_lt hRsmall
  have hSlice (p : ℝ × ℝ) (hp : p ∈ box) (hp₂ : 0 ≤ p.2) :
      Prod.mk (Z p) ⁻¹' E = quadraticSliceDisagreement (margin p) (sep p) (mix p) t := by
    have hp' := (hbiff p).1 hp
    obtain ⟨_,_,hxB,hzB,_⟩ := chart_proximity ht.le hs hd hsd hR hK hr htR hsR hw hx hp'
    have hxGeo := hGeoAt x hxB
    have hzGeo := hGeoAt (Z p) hzB
    have hzFeas := depthTriangle_of_scaled ht hzGeo.1 ((active_chart_order hxEq hs hd p).mpr hp₂) hzGeo.2.1
    have hEq := raw_slice_matches_quadratic (ε := s^2) hRho hRoot ht hCap hDen
      hxGeo.1 hzGeo.1 hDir.1 hzFeas hxGeo.2.2 hzGeo.2.2
    dsimp only at hEq
    rw [hOpt] at hEq
    exact hEq
  have hData : ∀ p ∈ box, 0 ≤ p.2 →
      f p = (volume (quadraticSliceDisagreement (margin p) (sep p) (mix p) t)).toReal/(t*s) ∧
      G/2 ≤ sep p ∧ |margin p/s^2-(1-F p)| ≤ η ∧ |mix p/s-m p| ≤ η ∧ |sep p-G| ≤ η ∧
      |m p| ≤ M ∧ |mix p| ≤ B*s ∧ margin p ≤ 2*s^2 := by
    intro p hp hp₂
    have hp' := (hbiff p).1 hp
    have hFc : f p = (volume (quadraticSliceDisagreement (margin p) (sep p) (mix p) t)).toReal/(t*s) := by
      unfold f S
      rw [hSlice p hp hp₂]
    have hRates' := hRates ht hs hd hsd hδ₁' hw hx hp' hxEq hStat hMu
    dsimp only at hRates'
    rw [hInv p.2] at hRates'
    have hrC : C₁*r ≤ η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr
    have hFm : |margin p/s^2-(1-F p)| ≤ η := hRates'.1.trans hrC
    have hMi : |mix p/s-m p| ≤ η := hRates'.2.1.trans hrC
    have hSe : |sep p-G| ≤ η := hRates'.2.2.trans hrC
    have hG' : G/2 ≤ sep p := by linarith only [(abs_le.mp hSe).1,hηG,hG]
    have hm : |m p| ≤ M := by
      have hq := chart_scaled_shift hs hd hsd hp'
      have hh := (norm_snd_le ((p.1,p.1+s/d*p.2):ℝ × ℝ)).trans hq
      change |p.1+s/d*p.2| ≤ 2*R at hh
      rw [hInv] at hh
      unfold m M
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    have hMix : |mix p| ≤ B*s := by
      have h := (abs_abs_sub_abs_le_abs_sub _ _).trans hMi
      have h' : |mix p/s| ≤ B := by
        unfold B
        linarith only [(abs_le.mp h).2, hm,hη₁]
      rwa [abs_div,abs_of_pos hs,div_le_iff₀ hs] at h'
    have hNonneg : 0 ≤ F p := by unfold F; positivity
    have hMargin : margin p ≤ 2*s^2 :=
      (div_le_iff₀ (sq_pos_of_pos hs)).1 (by linarith only [(abs_le.mp hFm).2,hNonneg,hη₁])
    exact ⟨hFc,hG',hFm,hMi,hSe,hm,hMix,hMargin⟩
  have hNeg : ∀ p ∈ box, p.2 < 0 → f p = 0 := by
    intro p _ hp
    have hEmpty := infeasible_depth_slice_empty (rho := rho) (k := w) (d := dir)
      (ε := s^2) (z := Z p) ht (fun h => hp.not_ge ((active_chart_order hxEq hs hd p).mp h.2))
    change Prod.mk (Z p) ⁻¹' E = ∅ at hEmpty
    simp [f,S,hEmpty]
  let gate := contactSamples (contactHessian rho (t,w)) dir (contactInfimum rho (t,w)+s^2*t^2)
  have hGate : MeasurableSet gate := contactSamples_measurable rho _ (t,w) dir
    ⟨hCap.1.le,hCap.2.le⟩
  have hPlus := measure_branch_gate t (show Measurable fun b : ℝ => Real.arcsin (t*b) by fun_prop) hGate
  have hMinus := measure_branch_gate t
    (show Measurable fun b : ℝ => Real.pi-Real.arcsin (t*b) by fun_prop) hGate
  have hEvent : MeasurableSet E := (hPlus.diff hMinus).union (hMinus.diff hPlus)
  obtain ⟨hf,hZero,hInt⟩ := active_integral_on_support (B := 16*B/G) ht hs hd x hEvent hSupp (by
    intro p hp
    by_cases hp₂ : 0 ≤ p.2
    · obtain ⟨hF,hD,_,_,_,_,hM,_⟩ := hData p ((hbiff p).2 hp) hp₂
      obtain ⟨hFinite,hBound⟩ := normalized_slice_uniform_bound (a := margin p) ht hs hG hD hM
      refine ⟨?_,?_⟩
      · change S p < ⊤
        unfold S
        rwa [hSlice p ((hbiff p).2 hp) hp₂]
      · change f p ≤ _
        rw [hF]
        exact hBound
    · have hEmpty := infeasible_depth_slice_empty (rho := rho) (k := w) (d := dir)
        (ε := s^2) (z := Z p) ht (fun h => hp₂ ((active_chart_order hxEq hs hd p).mp h.2))
      change Prod.mk (Z p) ⁻¹' E = ∅ at hEmpty
      change S p < ⊤ ∧ f p ≤ _
      simp [S,f,hEmpty,div_nonneg (by positivity : 0 ≤ 16*B) hG.le])
  obtain ⟨hg,hMode⟩ := active_model_integrable (K := 2*D*k) (G := G) hH hD ha hEll
  have hBoth : ∀ p ∉ box, f p = g p := by
    intro p hp
    have hf0 : f p = 0 := hZero p hp
    have hg0 : g p = 0 := hMode p (hModelR.trans (le_of_not_ge fun h => hp ((hbiff p).2 h)))
    rw [hf0,hg0]
  have hVol := compare_angular_integrals (ell := ell) hH hD hG ht hs ht₁ hs₁ htη
    (show 8*2*η ≤ G by linarith only [hηG]) hηκ (by norm_num) hB hM hBox hBoxFin hf hg hBoth hNeg hData
  have hProfile := active_model_integral (H := H) (G := G) hD.le hk.le (zero_lt_one.trans_le hEll)
  change ell*contactProfileMass H D k G (-ell) = ∫ p, g p at hProfile
  rw [hInt,hProfile]
  exact hVol.trans_eq (by unfold η; ring)

open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima JointDirectionReduction WeightedCappedLimit
open ContactCurve ContactProfile ContactCapCurvature ContactMultiplier ContactJointDirection
open ContactBranchActiveLimit ContactBranchDisagreementVolume ContactBranchUniformProfile ContactBranchDisagreementCoefficient
open ContactBranchVariableGeometry ContactSignedDensity ContactSublevelVolume ContactDeficit
open ContactOptimizerInvariantLaw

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

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
