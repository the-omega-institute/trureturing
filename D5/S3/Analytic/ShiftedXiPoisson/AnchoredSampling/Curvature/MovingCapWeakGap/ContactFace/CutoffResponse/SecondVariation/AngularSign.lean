/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/AngularSign
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The mixed weight can change sign only on sets with negligible quadratic contribution. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMixed
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Real

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.AngularSign

section
open Real Set Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMixed

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope (coefficients_cap_derivative)

private theorem outer_derivative_diagonal {rho : ℝ} (hr : rho ∈ Ioo 0 1) :
    fderiv ℝ (outerResidue rho) (1,1) (1,1) =
      -(2*(2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho)) := by
  have h₂ : 2-rho ≠ 0 := by linarith [hr.2]
  have h₃ : 2-rho-rho ≠ 0 := by linarith [hr.2]
  have h₁ : 1-rho ≠ 0 := (sub_pos.mpr hr.2).ne'
  have hOuter : DifferentiableAt ℝ (outerResidue rho) (1,1) := by
    unfold outerResidue
    fun_prop (disch := simp [h₂,h₃])
  have hDiag : HasDerivAt (fun m : ℝ => (m,m)) (1,1) 1 :=
    (hasDerivAt_id 1).prodMk (hasDerivAt_id 1)
  have hActual := hOuter.hasFDerivAt.comp_hasDerivAt_of_eq 1 hDiag rfl
  have hCap : DifferentiableAt ℝ (fun r => leadingGap r 1) rho := by
    unfold leadingGap
    fun_prop (disch := simp [h₂,h₁])
  have hScale : HasDerivAt (fun m : ℝ => rho*m) rho 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).const_mul rho
  have hMoved := hCap.hasDerivAt.comp_of_eq 1 hScale (by simp)
  have hRes := ((hMoved.div ((hasDerivAt_id 1).pow 2) (by norm_num)).const_mul 2)
  have hExpected : HasDerivAt (fun m => 2*(leadingGap (rho*m) 1 / m^2))
      (-(2*(2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho))) 1 := by
    change HasDerivAt (fun m => 2*(leadingGap (rho*m) 1 / m^2))
      (2*((deriv (fun r => leadingGap r 1) rho*rho*(1:ℝ)^2 -
        leadingGap (rho*1) 1*(2*(1:ℝ)^(2-1)*1))/((1:ℝ)^2)^2)) 1 at hRes
    convert hRes using 1
    norm_num
    ring
  have hPos : ∀ᶠ m : ℝ in 𝓝 1, 0 < m := Ioi_mem_nhds zero_lt_one
  have hLimit : Tendsto (fun m : ℝ => rho*m) (𝓝 1) (𝓝 rho) := by
    simpa only [mul_one] using hScale.continuousAt.tendsto
  have hSmall := hLimit.eventually_lt_const hr.2
  have hLocal : (fun m => outerResidue rho (m,m)) =ᶠ[𝓝 1]
      (fun m => 2*(leadingGap (rho*m) 1 / m^2)) := by
    filter_upwards [hPos,hSmall] with m hm hm'
    have h := (residues_at_collision hm hm').2
    change outerResidue rho (m,m) = 2*(leadingGap (rho*m) 1 / m^2)
    rw [show outerResidue rho (m,m) = 2*leadingGap rho m by linarith only [h]]
    simp only [leadingGap,mul_one,one_pow,one_mul,div_div]
    ring
  exact hActual.unique (hExpected.congr_of_eventuallyEq hLocal)

private theorem cutoff_horizontal_derivative_zero {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let alpha := 7*A-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let gamma := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
    let speed := -(k^2*alpha+gamma/k^3)/(2*D)
    deriv (fun r => mixedMovingTimeProfile rho k speed r k) k = 0 := by
  intro A D alpha gamma speed
  obtain ⟨hr,_,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  let p := 24*rho^3-42*rho^2+20*rho-8
  let P := p/(2*(1-rho)^2)
  let G := fderiv ℝ (outerResidue rho) (1,1) (1,1)
  have hG : G = -2*gamma := by simpa [G,gamma] using outer_derivative_diagonal hr
  have hPoly : alpha + 3*P = 0 := by
    dsimp only [alpha,A,P,p]
    rw [(coefficients_cap_derivative hr).1]
    simp only [anchorScaleCoefficient,mul_one,one_pow]
    field_simp [(sub_pos.mpr hr.2).ne']
    unfold anchorRadialNumerator at hRoot
    nlinarith only [hRoot]
  have hEq (r : ℝ) : mixedMovingTimeProfile rho k speed r k =
      r^3*P - (G/4)/r^2 - 2*D*(r*speed) := by
    simp only [mixedMovingTimeProfile,sub_self,mul_zero,zero_mul,zero_pow,zero_add,
      add_zero,show (2:ℕ)≠0 by norm_num, P,G,p]
    ring
  have hCubic := ((hasDerivAt_id k).pow 3).mul_const P
  have hOuter := (hasDerivAt_const k (G/4)).div ((hasDerivAt_id k).pow 2)
    (pow_ne_zero 2 hk₀.ne')
  have hLinear := ((hasDerivAt_id k).mul_const speed).const_mul (2*D)
  have h := (hCubic.sub hOuter).sub hLinear
  have hj : HasDerivAt (fun r => mixedMovingTimeProfile rho k speed r k)
      (3*k^2*P+G/(2*k^3)-2*D*speed) k := by
    convert h using 1
    · funext r
      exact hEq r
    · simp only [id_eq,one_mul,Nat.reduceSub,Pi.pow_apply]
      field_simp [hk₀.ne']
      ring
  rw [hj.deriv,hG]
  dsimp only [speed]
  rw [show alpha = -(3*P) by linarith only [hPoly]]
  have hD₀ : D ≠ 0 := hD.ne'
  field_simp [hk₀.ne',hD₀]
  ring

open MeasureTheory
open scoped ContDiff
open MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactBranchJointGeometry
open MovingCapWeakGap.ContactBranchSmallExcess
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMixed
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData (transverse_cutoff_mixed_germ)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMixed (actual_mixed_offset_jet)

private theorem actual_factored_mixed_ray_jet
    {rho k slope ds : ℝ} {x : ℝ × ℝ → ℝ × ℝ} {gap : ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hg₀ : gap 0 = 0) (hg : HasDerivAt gap ds 0)
    (q : ℝ × ℝ) :
    let D := radialCoefficient rho rho 1
    HasDerivAt (fun t => mixedAverage rho ((t,k+slope*t,x (t,k+slope*t)),gap t,q))
      ((12*D*k^2+2*D*ds*q.1)*q.2) 0 := by
  intro D
  obtain ⟨hRho,_,_,_,hk₀,_⟩ := moving_stationary_branch hRoot hk
  obtain ⟨hxC, hxLine⟩ := stationary_contact_germ hRoot hk hx₀ hx hStat
  let V := fderiv ℝ x (0,k)
  have hFDx : HasFDerivAt x V (0,k) := (hxC.differentiableAt (by norm_num)).hasFDerivAt
  let X := V (1,0)
  have hTX : HasDerivAt (fun t => x (t,k)) X 0 := by
    have hLine : HasDerivAt (fun t : ℝ => (t,k)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 k)
    exact hFDx.comp_hasDerivAt_of_eq 0 hLine rfl
  have hTrans : V (0,1) = (0,1) := by
    have hLine : HasDerivAt (fun w : ℝ => ((0:ℝ),w)) (0,1) k :=
      (hasDerivAt_const k (0:ℝ)).prodMk (hasDerivAt_id k)
    have hComp := hFDx.comp_hasDerivAt_of_eq k hLine rfl
    have hId : HasDerivAt (fun w : ℝ => (k,w)) (0,1) k :=
      (hasDerivAt_const k k).prodMk (hasDerivAt_id k)
    exact hComp.unique (hId.congr_of_eventuallyEq hxLine)
  have hLine : HasDerivAt (fun t : ℝ => (t,k+slope*t)) (1,slope) 0 := by
    have hw : HasDerivAt (fun t => k+slope*t) slope 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul slope).const_add k)
    exact (hasDerivAt_id 0).prodMk hw
  have hX : HasDerivAt (fun t => x (t,k+slope*t)) (X+slope • ((0,1) : ℝ × ℝ)) 0 := by
    have h := hFDx.comp_hasDerivAt_of_eq 0 hLine (by simp)
    rw [show ((1,slope) : ℝ × ℝ) = (1,0)+slope • ((0,1) : ℝ × ℝ) by
      ext <;> simp [smul_eq_mul],map_add,map_smul,hTrans] at h
    exact h
  let z₀ : ChartParameter := ((0,k,k,k),0,q)
  let L := fderiv ℝ (mixedAverage rho) z₀
  have hFD : HasFDerivAt (mixedAverage rho) L z₀ :=
    ((actual_mixed_has_smooth_derivative_average hRho hk₀.ne' q).differentiableAt
      (by norm_num)).hasFDerivAt
  let time : ChartParameter := ((1,0,X),ds,(0,0))
  let transverse : ChartParameter := ((0,1,(0,1)),0,(0,0))
  let offset : ChartParameter := ((0,0,(0,0)),1,(0,0))
  have hTime : L time = (12*D*k^2+2*D*ds*q.1)*q.2 := by
    have hP : HasDerivAt (fun t => ((t,k,x (t,k)),gap t,q)) time 0 :=
      (((hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 k).prodMk hTX))).prodMk
        (hg.prodMk (hasDerivAt_const 0 q))
    have h := actual_moving_mixed_chart_time_jet hRoot hk hx₀ hx hStat hg₀ hg
      (dir := fun _ => q) rfl (hasDerivAt_const 0 q)
    have hz := cutoff_horizontal_derivative_zero hRoot hk
    change HasDerivAt (fun t => mixedAverage rho ((t,k,x (t,k)),gap t,q))
      (-deriv (fun r => mixedMovingTimeProfile rho k
        (-(k^2*(7*anchorScaleCoefficient rho 1-rho*deriv (fun r => anchorScaleCoefficient r 1) rho)+
          (2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho)/k^3)/(2*D)) r k) k*q.1
       +12*D*k^2*q.2+ds*(2*D*q.1*q.2)+2*D*k*0) 0 at h
    dsimp only [D] at h
    rw [hz] at h
    simp only [neg_zero,zero_mul,zero_add,mul_zero,add_zero] at h
    have hResult := (hFD.comp_hasDerivAt_of_eq 0 hP (by simp [z₀,hx₀,hg₀])).unique h
    rw [hResult]
    ring
  have hStatTrans : ∀ᶠ w in 𝓝 k, movingGradient rho ((0,w),(k,w)) = 0 := by
    have hLine : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝 k) (𝓝 (0,k)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hxLine,hLine.eventually hStat] with w hxw hw
    simpa only [hxw] using hw
  have hTotalTrans : L (transverse+offset) = 2*D*q.1*q.2 := by
    have hP : HasDerivAt (fun w : ℝ => ((0,w,k,w),w-k,q)) (transverse+offset) k := by
      have hW := (hasDerivAt_id k)
      have hD := (hasDerivAt_id k).sub_const k
      have hFull := (((hasDerivAt_const k (0:ℝ)).prodMk
        (hW.prodMk ((hasDerivAt_const k k).prodMk hW))).prodMk
        (hD.prodMk (hasDerivAt_const k q)))
      have hVec : transverse + offset = ((0,1,0,1),1,(0,0)) := by
        simp [transverse,offset]
      rw [hVec]
      exact hFull
    let B := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    have hB : B = 2*D := by
      dsimp [B,D]
      simpa only [neg_div, neg_mul] using
        MovingCapWeakGap.ContactBranchSmallExcess.radial_mixed_identity hRoot hRho
    have hGerm := transverse_cutoff_mixed_germ hRoot hk hRho hk₀.ne' hStatTrans q
    have hLine : Tendsto (fun w : ℝ => (w,q)) (𝓝 k) (𝓝 (k,q)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hFormula : HasDerivAt (fun w => B*(k+(w-k)*q.1)*q.2) (2*D*q.1*q.2) k := by
      have h := ((((hasDerivAt_id k).sub_const k).mul_const q.1).const_add k).const_mul B
      simpa [hB,id_eq] using h.mul_const q.2
    have h := hFormula.congr_of_eventuallyEq (hLine.eventually hGerm)
    exact (hFD.comp_hasDerivAt_of_eq k hP (by simp [z₀])).unique h
  have hOffset : L offset = 2*D*q.1*q.2 := by
    have hP : HasDerivAt (fun d : ℝ => ((0,k,k,k),d,q)) offset 0 :=
      (hasDerivAt_const 0 ((0,k,k,k) : ℝ × ℝ × ℝ × ℝ)).prodMk
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 q))
    exact (hFD.comp_hasDerivAt_of_eq 0 hP rfl).unique (actual_mixed_offset_jet hRoot hk q)
  have hTransverse : L transverse = 0 := by rw [map_add,hOffset] at hTotalTrans; linarith
  have hPath : HasDerivAt (fun t => ((t,k+slope*t,x (t,k+slope*t)),gap t,q))
      (time+slope • transverse) 0 := by
    have hW : HasDerivAt (fun t => k+slope*t) slope 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul slope).const_add k)
    have hFull : HasDerivAt (fun t => ((t,k+slope*t,x (t,k+slope*t)),gap t,q))
        ((1,slope,X+slope • ((0,1) : ℝ × ℝ)),ds,(0,0)) 0 :=
      (((hasDerivAt_id 0).prodMk (hW.prodMk hX))).prodMk (hg.prodMk (hasDerivAt_const 0 q))
    simpa [time,transverse,smul_eq_mul] using hFull
  have h₁ := hFD.comp_hasDerivAt_of_eq 0 hPath (by simp [z₀,hx₀,hg₀])
  rw [map_add,map_smul,hTransverse,smul_zero,add_zero,hTime] at h₁
  exact h₁

open Filter Set Metric
open scoped Topology ContDiff

private theorem compact_uniform_linearization
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (hK : IsCompact K)
    (F : ℝ × X → ℝ) (hF : ∀ x ∈ K, ContDiffAt ℝ 1 F (0,x))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ t : ℝ, 0 ≤ t → t < η → ∀ x ∈ K,
      |F (t,x)-F (0,x)-t*(fderiv ℝ F (0,x) (1,0))| ≤ ε*t := by
  let D (p : ℝ × X) := fderiv ℝ F p (1,0)
  let S := {p : ℝ × X | ContDiffAt ℝ 1 F p}
  let U := S ∩ interior {p : ℝ × X | |D p - D (0,p.2)| < ε}
  have hOpen : IsOpen U := by
    apply IsOpen.inter _ isOpen_interior
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact (show ContDiffAt ℝ 1 F p from hp).eventually (by norm_num)
  have hBase (x : X) (hx : x ∈ K) : (0,x) ∈ U := by
    refine ⟨hF x hx, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hD : ContinuousAt D (0,x) :=
      ((hF x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    have hD₀ : ContinuousAt (fun p : ℝ × X => D (0,p.2)) (0,x) := by
      have hPath : ContinuousAt (fun p : ℝ × X => ((0:ℝ),p.2)) (0,x) := by fun_prop
      exact hD.comp_of_eq hPath rfl
    have hNorm := (hD.sub hD₀).abs
    exact hNorm.eventually_lt continuousAt_const (by simpa using hε)
  obtain ⟨u,v,hu,hv,h0,hKV,hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0:ℝ))) hK hOpen
      (fun p hp => by
        obtain ⟨t,x⟩ := p
        obtain ⟨ht,hx⟩ := hp
        have h : t = 0 := mem_singleton_iff.mp ht
        simpa only [h] using hBase x hx)
  obtain ⟨η,hη,hBall⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨η,hη,?_⟩
  intro t ht0 htη x hx
  let f (z : ℝ) := F (z,x) - z*D (0,x)
  let f' (z : ℝ) := D (z,x) - D (0,x)
  have hDomain (z : ℝ) (hz : z ∈ Icc 0 t) : (z,x) ∈ U := by
    apply hUV
    refine ⟨hBall ?_, hKV hx⟩
    simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.1] using hz.2.trans_lt htη
  have hDeriv (z : ℝ) (hz : z ∈ Icc 0 t) : HasDerivWithinAt f (f' z) (Icc 0 t) z := by
    have hCont : ContDiffAt ℝ 1 F (z,x) := (hDomain z hz).1
    have hF' := (hCont.differentiableAt (by norm_num)).hasFDerivAt
    have hPath : HasDerivAt (fun t : ℝ => (t,x)) (1,0) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z x)
    have hComp : HasDerivAt (fun t => F (t,x)) (D (z,x)) z :=
      hF'.comp_hasDerivAt_of_eq z hPath rfl
    have hLin : HasDerivAt (fun t : ℝ => t*D (0,x)) (D (0,x)) z := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id z).mul_const (D (0,x))
    have hSub := (hComp.sub hLin).hasDerivWithinAt (s := Icc 0 t)
    exact hSub.congr (fun _ _ => rfl) rfl
  have hBound (z : ℝ) (hz : z ∈ Ico 0 t) : ‖f' z‖ ≤ ε := by
    have h := interior_subset (hDomain z (Ico_subset_Icc_self hz)).2
    change |D (z,x) - D (0,x)| < ε at h
    exact (Real.norm_eq_abs _).symm ▸ h.le
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hDeriv hBound t ⟨ht0,le_rfl⟩
  have hArg : f t - f 0 = F (t,x)-F (0,x)-t*(fderiv ℝ F (0,x) (1,0)) := by
    dsimp [f,D]
    ring
  simpa only [hArg,Real.norm_eq_abs,sub_zero] using h

open MeasureTheory
private theorem sign_loss_bound {a b : ℝ} (s : ℝ) (hs : |s| ≤ 1) (hb : |b| = s*b) :
    ‖|a| - s*a‖ ≤ 2 * |a-b| := by
  rw [Real.norm_eq_abs]
  have h := abs_abs_sub_abs_le_abs_sub a b
  have h' : |s * (b-a)| ≤ |a-b| := by
    rw [abs_mul, abs_sub_comm b a]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  calc
    _ = |(|a|-|b|) + s*(b-a)| := by rw [hb]; congr 1; ring
    _ ≤ abs (|a| - |b|) + |s*(b-a)| := abs_add_le _ _
    _ ≤ 2*|a-b| := by linarith only [h,h']

private theorem sign_loss_supported {a b m t B e : ℝ} (ht : 0 ≤ t)
    (hsmall : t*B ≤ 1/2) (hb : |b| ≤ B*|a|)
    (hm : |m-(a+t*b)| ≤ e) :
    let sign : ℝ := if 0 < a then 1 else -1
    (‖|m|-sign*m‖ ≤ 2*e) ∧ (2*e < |a| → |m|-sign*m = 0) := by
  have hScale : |t*b| ≤ |a|/2 := by
    rw [abs_mul,abs_of_nonneg ht]
    calc
      t*|b| ≤ t*(B*|a|) := mul_le_mul_of_nonneg_left hb ht
      _ = (t*B)*|a| := (mul_assoc _ _ _).symm
      _ ≤ (1/2)*|a| := mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)
      _ = _ := by ring
  have hScaleL := (abs_le.mp hScale).1
  have hScaleU := (abs_le.mp hScale).2
  have hmL := (abs_le.mp hm).1
  have hmU := (abs_le.mp hm).2
  dsimp only
  split
  · rename_i ha
    have hb0 : 0 ≤ a+t*b := by rw [abs_of_pos ha] at hScaleL; linarith
    refine ⟨(sign_loss_bound (a := m) (b := a+t*b) 1 (by norm_num) (by simp [abs_of_nonneg hb0])).trans ?_, ?_⟩
    · linarith only [hm]
    · intro hfar
      rw [abs_of_pos ha] at hfar hScaleL
      have hm0 : 0 ≤ m := by linarith only [hfar,hScaleL,hmL]
      simp [abs_of_nonneg hm0]
  · rename_i ha
    have ha' := le_of_not_gt ha
    have hb0 : a+t*b ≤ 0 := by rw [abs_of_nonpos ha'] at hScaleU; linarith
    refine ⟨(sign_loss_bound (a := m) (b := a+t*b) (-1) (by norm_num) (by simp [abs_of_nonpos hb0])).trans ?_, ?_⟩
    · linarith only [hm]
    · intro hfar
      rw [abs_of_nonpos ha'] at hfar hScaleU
      have hm0 : m ≤ 0 := by linarith only [hfar,hScaleU,hmU]
      simp [abs_of_nonpos hm0]

private theorem compact_weighted_sign_replacement
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (K : Set X) (hK : IsCompact K)
    (hSupport : ∀ᵐ x ∂μ, x ∈ K)
    (F : ℝ × X → ℝ) (hF : ∀ x ∈ K, ContDiffAt ℝ 1 F (0,x))
    (weight : ℝ → X → ℝ) {B M W : ℝ}
    (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hWeight : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K, |weight t x| ≤ W)
    (hMass : ∀ δ : ℝ, 0 ≤ δ → μ.real {x | |F (0,x)| ≤ δ} ≤ M*δ)
    (hFirst : ∀ x ∈ K, |fderiv ℝ F (0,x) (1,0)| ≤ B*|F (0,x)|) :
    Tendsto (fun t : ℝ => (∫ x, weight t x *
      (|F (t,x)|-(if 0 < F (0,x) then 1 else -1)* F (t,x)) ∂μ) / t^2)
      (𝓝[>] 0) (𝓝 0) := by
  let E (t : ℝ) (x : X) := weight t x *
      (|F (t,x)|-(if 0 < F (0,x) then 1 else -1)*F (t,x))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t*B ≤ 1/2 :=
    ((by simpa using ht.mul_const B :
      Tendsto (fun t : ℝ => t*B) (𝓝[>] (0 : ℝ)) (𝓝 0))).eventually_le_const (by norm_num)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  apply Metric.tendsto_nhds.2
  intro ε hε
  let C := 4*W*M+1
  have hC : 0 < C := by dsimp [C]; positivity
  let η := √(ε/(2*C))
  have hη : 0 < η := Real.sqrt_pos.2 (div_pos hε (by positivity))
  obtain ⟨δ,hδ,hT⟩ := compact_uniform_linearization K hK F hF η hη
  have hδevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [hδevent,hsmall,hpos,hWeight] with t htδ htB ht0 hWt
  let e := t*η
  let S := {x : X | |F (0,x)| ≤ 2*e}
  have he : 0 ≤ e := mul_nonneg ht0.le hη.le
  have hPoint (x : X) (hx : x ∈ K) : ‖E t x‖ ≤ W*(2*e) ∧ (x ∉ S → E t x = 0) := by
    have hErr : |F (t,x)-(F (0,x)+t*(fderiv ℝ F (0,x) (1,0)))| ≤ e := by
      simpa only [← sub_sub, e, mul_comm t η] using hT t ht0.le htδ x hx
    have hLoss := sign_loss_supported ht0.le htB (hFirst x hx) hErr
    constructor
    · unfold E
      rw [norm_mul, Real.norm_eq_abs (weight t x)]
      exact mul_le_mul (hWt x hx) hLoss.1 (norm_nonneg _) hW
    · intro hxS
      unfold E
      rw [hLoss.2 (lt_of_not_ge hxS), mul_zero]
  have hIntegral : ‖∫ x, E t x ∂μ‖ ≤ W*(2*e) * μ.real S := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
      (hSupport.mono fun x hx hS => (hPoint x hx).2 hS)]
    exact norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _)
      (hSupport.mono fun x hx _ => (hPoint x hx).1)
  have hBound := hIntegral.trans
    (mul_le_mul_of_nonneg_left (hMass (2*e) (by positivity)) (by positivity))
  rw [show W*(2*e)*(M*(2*e)) = (4*W*M*η^2)*t^2 by dsimp [e]; ring] at hBound
  change dist ((∫ x, E t x ∂μ)/t^2) 0 < ε
  rw [dist_zero_right,norm_div,Real.norm_eq_abs (t^2),abs_of_nonneg (sq_nonneg t)]
  have hBound' := (div_le_iff₀ (sq_pos_of_pos ht0)).2 hBound
  apply hBound'.trans_lt
  have hηsq : η^2 = ε/(2*C) := Real.sq_sqrt (by positivity)
  have hCbound : 4*W*M ≤ C := by dsimp [C]; linarith
  calc
    _ ≤ C*η^2 := mul_le_mul_of_nonneg_right hCbound (sq_nonneg η)
    _ = ε/2 := by rw [hηsq]; field_simp [hC.ne']
    _ < ε := by linarith

open Real Set MeasureTheory
open scoped ENNReal
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass

private theorem signed_sine_small_sublevel_measure (δ : ℝ) (hδ : 0 ≤ δ) :
    (volume.restrict (Ioo (-π) π)).real {θ : ℝ | |sin θ| ≤ δ} ≤ 2*π*δ := by
  rw [measureReal_restrict_apply' measurableSet_Ioo]
  let r := π*δ/2
  let A := Icc (-r) r
  let B := Icc (π-r) π
  let C := Icc (-π) (-π+r)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hNear {θ : ℝ} (hθ : |θ| ≤ π/2) (hSin : |sin θ| ≤ δ) : |θ| ≤ r := by
    have hlow := (mul_abs_le_abs_sin hθ).trans hSin
    have hmul := mul_le_mul_of_nonneg_left hlow pi_pos.le
    rw [show π*(2/π*|θ|) = 2*|θ| by field_simp [pi_ne_zero]] at hmul
    dsimp [r]
    linarith
  have hSub : {θ : ℝ | |sin θ| ≤ δ} ∩ Ioo (-π) π ⊆ A ∪ (B ∪ C) := by
    intro θ hθ
    rcases hθ with ⟨hSin,hLo,hHi⟩
    change |sin θ| ≤ δ at hSin
    by_cases hCenter : |θ| ≤ π/2
    · exact Or.inl (abs_le.mp (hNear hCenter hSin))
    · apply Or.inr
      by_cases hθ : 0 ≤ θ
      · rw [abs_of_nonneg hθ] at hCenter
        have h : |sin (π-θ)| ≤ δ := by simpa only [sin_pi_sub] using hSin
        have h₀ : 0 ≤ π-θ := by linarith
        have hClose := hNear (θ := π-θ) (by rw [abs_of_nonneg h₀]; linarith) h
        rw [abs_of_nonneg h₀] at hClose
        exact Or.inl ⟨by linarith,hHi.le⟩
      · have hθ' := le_of_not_ge hθ
        rw [abs_of_nonpos hθ'] at hCenter
        have h : |sin (θ+π)| ≤ δ := by simpa only [sin_add_pi,abs_neg] using hSin
        have h₀ : 0 ≤ θ+π := by linarith
        have hClose := hNear (θ := θ+π) (by rw [abs_of_nonneg h₀]; linarith) h
        rw [abs_of_nonneg h₀] at hClose
        exact Or.inr ⟨hLo.le,by linarith⟩
  have hCoverFinite : volume (A ∪ (B ∪ C)) ≠ (∞ : ℝ≥0∞) := by
    have hfin (a b : ℝ) : volume (Icc a b) < (∞ : ℝ≥0∞) := by rw [volume_Icc]; exact ENNReal.ofReal_lt_top
    exact (measure_union_lt_top (hfin _ _) (measure_union_lt_top (hfin _ _) (hfin _ _))).ne
  calc
    _ ≤ volume.real (A ∪ (B ∪ C)) := measureReal_mono hSub hCoverFinite
    _ ≤ volume.real A+(volume.real B+volume.real C) :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ = _ := by
      dsimp [A,B,C]
      rw [volume_real_Icc_of_le (by linarith : -r ≤ r),
        volume_real_Icc_of_le (by linarith : π-r ≤ π),
        volume_real_Icc_of_le (by linarith : -π ≤ -π+r)]
      dsimp [r]
      ring

private theorem polar_angular_sine_small_sublevel_measure (δ : ℝ) (hδ : 0 ≤ δ) :
    polarUnitMeasure.real {z : PolarPoint | |sin z.1| ≤ δ} ≤ 2*π*δ := by
  let S : Set ℝ := {θ : ℝ | |sin θ| ≤ δ}
  have hSet : {z : PolarPoint | |sin z.1| ≤ δ} = S ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext z
    simp [S]
  rw [hSet]
  rw [measureReal_def, polarUnitMeasure, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod]
  simpa only [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
    ← measureReal_def] using signed_sine_small_sublevel_measure δ hδ

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass

private theorem actual_factored_polar_sign_replacement
    {rho k slope s R₀ : ℝ}
    {x : ℝ × ℝ → ℝ × ℝ} {W : ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0) (hW' : HasDerivAt W s 0)
    {R : ℝ × PolarPoint → ℝ}
    (hR₀ : ∀ z ∈ polarUnitBox, R (0,z) = R₀)
    (hR : ∀ z ∈ polarUnitBox, ContDiffAt ℝ 1 R (0,z))
    (weight : ℝ → PolarPoint → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hWeight : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ polarUnitBox, |weight t z| ≤ M) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let q (θ : ℝ) := (cos θ/√H,sin θ/√D)
    let gap (t : ℝ) := k+slope*t-W t
    let F (p : ℝ × PolarPoint) := mixedAverage rho
      ((p.1,k+slope*p.1,x (p.1,k+slope*p.1)),gap p.1*R p*p.2.2.2,q p.2.1)
    Tendsto (fun t : ℝ => (∫ z, weight t z *
      (|F (t,z)|-(if 0 < sin z.1 then 1 else -1)*F (t,z)) ∂polarUnitMeasure)/t^2)
      (𝓝[>] 0) (𝓝 0) := by
  intro H D q gap F
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := by dsimp [H]; positivity
  have hDp : 0 < D := hD
  have hc := (stationary_contact_germ hRoot hk hx₀ hx hStat).1
  have hgap₀ : gap 0 = 0 := by simp [gap,hW₀]
  have hgap' : HasDerivAt gap (slope-s) 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).const_mul slope).const_add k).sub hW'
    convert h using 1
    · rfl
    · ring
  let chart (p : ℝ × PolarPoint) : ChartParameter :=
    ((p.1,k+slope*p.1,x (p.1,k+slope*p.1)),gap p.1*R p*p.2.2.2,q p.2.1)
  have hChart₀ (z : PolarPoint) : chart (0,z) = ((0,k,k,k),0,q z.1) := by
    simp [chart,hx₀,hgap₀]
  have hF (z : PolarPoint) (hz : z ∈ polarUnitBox) : ContDiffAt ℝ 1 F (0,z) := by
    have hSeg₀ : (fun p : ℝ × PolarPoint => (p.1,k+slope*p.1)) (0,z) = (0,k) := by simp
    have hSeg : ContDiffAt ℝ 1 (fun p : ℝ × PolarPoint => (p.1,k+slope*p.1)) (0,z) := by fun_prop
    have hC₁ : ContDiffAt ℝ 1 x ((fun p : ℝ × PolarPoint => (p.1,k+slope*p.1)) (0,z)) := hSeg₀ ▸ hc.of_le (by norm_num)
    have hxAt : ContDiffAt ℝ 1 (fun p : ℝ × PolarPoint => x (p.1,k+slope*p.1)) (0,z) :=
      hC₁.comp (0,z) hSeg
    have hGap : ContDiffAt ℝ 1 gap 0 := by unfold gap; fun_prop (disch := assumption)
    have hRAt := hR z hz
    have hChart : ContDiffAt ℝ 1 chart (0,z) := by
      unfold chart q
      fun_prop (disch := assumption)
    have hm := actual_mixed_has_smooth_derivative_average hRho hk₀.ne' (q z.1)
    rw [← hChart₀ z] at hm
    exact hm.comp (0,z) hChart
  let α := 2*D*k/√D
  have hα : 0 < α := by dsimp only [α]; positivity
  have hA₀ (z : PolarPoint) : F (0,z) = α*sin z.1 := by
    change mixedAverage rho (chart (0,z)) = _
    rw [hChart₀, mixed_average_at_contact hRoot hk]
    dsimp [α,q]
    ring
  have hDeriv (z : PolarPoint) (hz : z ∈ polarUnitBox) :
      fderiv ℝ F (0,z) (1,0) =
        (12*D*k^2+2*D*((slope-s)*R₀*z.2.2)*(q z.1).1)*(q z.1).2 := by
    let j (t : ℝ) := gap t * R (t,z) * z.2.2
    have hRline : ContDiffAt ℝ 1 (fun t : ℝ => R (t,z)) 0 :=
      (hR z hz).comp (0:ℝ) (show ContDiffAt ℝ 1 (fun t : ℝ => (t,z)) 0 by fun_prop)
    have hR' : HasDerivAt (fun t : ℝ => R (t,z)) (deriv (fun t : ℝ => R (t,z)) 0) 0 :=
      (hRline.differentiableAt (by norm_num)).hasDerivAt
    have hJ₀ : j 0 = 0 := by simp [j,hgap₀]
    have hJ : HasDerivAt j ((slope-s)*R₀*z.2.2) 0 := by
      have h := (hgap'.mul hR').mul_const z.2.2
      rw [hgap₀,hR₀ z hz,zero_mul,add_zero] at h
      exact h
    have hJreal := actual_factored_mixed_ray_jet (slope := slope) hRoot hk hx₀ hx hStat hJ₀ hJ (q z.1)
    have hPath : HasDerivAt (fun t : ℝ => (t,z)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 z)
    have hFDeriv := ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt
    exact (hFDeriv.comp_hasDerivAt_of_eq 0 hPath rfl).unique hJreal
  have hMeasure (δ : ℝ) (hδ : 0 ≤ δ) :
      polarUnitMeasure.real {z | |F (0,z)| ≤ δ} ≤ (2*π/α)*δ := by
    have hSet : {z | |F (0,z)| ≤ δ} = {z : PolarPoint | |sin z.1| ≤ δ/α} := by
      ext z
      simp only [Set.mem_ofPred_eq,hA₀,abs_mul,abs_of_pos hα]
      exact ⟨fun h => (le_div_iff₀ hα).2 (by simpa [mul_comm] using h),
        fun h => by simpa [mul_comm] using (le_div_iff₀ hα).1 h⟩
    rw [hSet,show 2*π/α*δ = 2*π*(δ/α) by ring]
    exact polar_angular_sine_small_sublevel_measure _ (div_nonneg hδ hα.le)
  let N := (|12*D*k^2|+|2*D*((slope-s)*R₀)|/√H)/(2*D*k)
  have hFirst (z : PolarPoint) (hz : z ∈ polarUnitBox) :
      |fderiv ℝ F (0,z) (1,0)| ≤ N*|F (0,z)| := by
    rw [hDeriv z hz,hA₀,abs_mul,abs_mul,abs_of_pos hα]
    have hSqrtD : 0 < √D := Real.sqrt_pos.2 hD
    have hSqrtH : 0 < √H := Real.sqrt_pos.2 hH
    have hDir : |(q z.1).1| ≤ 1/√H := by
      change |cos z.1/√H| ≤ 1/√H
      rw [abs_div,abs_of_pos hSqrtH]
      exact div_le_div_of_nonneg_right (abs_cos_le_one _) hSqrtH.le
    have hShift : |2*D*((slope-s)*R₀*z.2.2)*(q z.1).1| ≤ |2*D*((slope-s)*R₀)|/√H := by
      rw [show 2*D*((slope-s)*R₀*z.2.2) = (2*D*((slope-s)*R₀))*z.2.2 by ring,
        abs_mul,abs_mul,abs_of_nonneg hz.2.2.1,div_eq_mul_inv]
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hz.2.2.2)
        (by simpa only [one_div] using hDir) (abs_nonneg _) (abs_nonneg _)
    have hCoeff := (abs_add_le (12*D*k^2) (2*D*((slope-s)*R₀*z.2.2)*(q z.1).1)).trans
      (add_le_add le_rfl hShift)
    have hL := mul_le_mul_of_nonneg_right hCoeff (abs_nonneg ((q z.1).2))
    convert hL using 1
    change N*(α*|sin z.1|) = (|12*D*k^2|+|2*D*((slope-s)*R₀)|/√H)*|sin z.1/√D|
    rw [abs_div,abs_of_pos hSqrtD]
    dsimp only [N,α]
    field_simp [hD.ne',hk₀.ne',hSqrtD.ne']
  have hResult := compact_weighted_sign_replacement polarUnitMeasure polarUnitBox
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) polarUnitMeasure_ae_mem
    F hF weight (B := N) (M := 2*π/α) (W := M) (by positivity) hM hWeight hMeasure hFirst
  have hSign (z : PolarPoint) : (0 < F (0,z)) ↔ 0 < sin z.1 := by
    rw [hA₀]
    exact mul_pos_iff_of_pos_left hα
  simpa only [hSign] using hResult

open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel
open MovingCapWeakGap.ContactFace.UpperFaceMinimum
open JointDirectionReduction MovingCapWeakGap.ContactProfile

private theorem mixed_average_factor
    (rho u d : ℝ) (p : Param) (q : ℝ × ℝ) :
    mixedAverage rho (p,d,u • q) = u * mixedAverage rho (p,d*u,q) := by
  have hSeg (s : ℝ) :
      sampleSegment (((p,d,u • q) : ChartParameter),s) =
        sampleSegment (((p,d*u,q) : ChartParameter),s) := by
    simp [sampleSegment,sampleBase,mul_smul]
  unfold mixedAverage
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [hSeg]
  simp only [sampleDisplacement,map_smul,smul_eq_mul]

theorem actual_polar_sign_loss_on_ray
    {rho k slope S : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hb : ContDiffAt ℝ 1 b 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    b 0 = a → √a < S →
    let chart := polarChart (H := H) (D := D) W x
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let F (u : PolarArguments) := energyAverage rho (chart u) -
      (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
    let rad (u : LevelParameter × (ℝ × ℝ)) := sSup {r ∈ Icc (√a/2) S | F (u,r) = 0}
    let p (t : ℝ) : LevelParameter := ((t,k+slope*t),b t)
    let r (t : ℝ) (z : PolarPoint) := rad (p t,z.1,z.2.1)
    let c₁ (t : ℝ) (z : PolarPoint) := c ((p t,z.1,z.2.1),r t z*z.2.2)
    let g₁ (t : ℝ) (z : PolarPoint) :=
      4*(r t z)^2*z.2.2/(√H*√D*U ((p t,z.1,z.2.1),r t z*z.2.2))
    Tendsto (fun t : ℝ => (∫ z,
      (|c₁ t z|-(if 0 < sin z.1 then 1 else -1)*c₁ t z)*g₁ t z ∂polarUnitMeasure)/t^2)
      (𝓝[>] 0) (𝓝 0) := by
  intro H D a hb₀ hS chart c g U F rad p r c₁ g₁
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₀ := sqrt_pos.mpr ha
  have hX := (stationary_contact_germ hRoot hk hx₀ hx hStat).1.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  let p₀ : LevelParameter := ((0,k),a)
  have hp₀ : p 0 = p₀ := by simp [p,p₀,hb₀]
  have hp : ContDiffAt ℝ 1 p 0 := by unfold p; fun_prop (disch := assumption)
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hContact := actual_polar_contact_data hRoot hk hW₀ hW hx₀ hX
  have hFSmooth (z : ℝ × ℝ) (u : ℝ) : ContDiffAt ℝ 1 F ((p₀,z),u) := (hContact z u).2.2.2.2.1
  have hF₀ (z : ℝ × ℝ) (u : ℝ) : F ((p₀,z),u) = u^2-a := (hContact z u).2.2.2.2.2
  have hRadAt (z : ℝ × ℝ) (hz : z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1) :
      rad (p₀,z) = √a ∧ ContDiffAt ℝ 1 rad (p₀,z) := by
    let point : PolarPoint := (z.1,z.2,1)
    have hPoint : point ∈ polarUnitBox := ⟨hz.1,hz.2,by norm_num⟩
    have hFactors := fixed_interval_polar_factors_at_contact (c := Prod.snd)
      (U := fun _ => 1) (J := 1) ha hS one_ne_zero
      (fun z _ u _ => hFSmooth z u) (fun z _ u => hF₀ z u)
      (fun _ _ _ _ => contDiffAt_snd) (fun _ _ _ _ => ⟨contDiffAt_const,one_ne_zero⟩)
      point hPoint
    let lift (v : LevelParameter × (ℝ × ℝ)) : LevelParameter × PolarPoint :=
      (v.1,v.2.1,v.2.2,1)
    have hLift : ContDiffAt ℝ 1 lift (p₀,z) := by unfold lift; fun_prop
    have hComp := hFactors.2.1.comp (p₀,z) hLift
    exact ⟨hFactors.1, by simpa [rad, lift, Function.comp_def, mul_one] using hComp⟩
  let R (u : ℝ × PolarPoint) := r u.1 u.2
  have hR₀ (z : PolarPoint) (hz : z ∈ polarUnitBox) : R (0,z) = √a := by
    dsimp only [R,r]
    rw [hp₀]
    exact (hRadAt _ ⟨hz.1,hz.2.1⟩).1
  have hRSmooth (z : PolarPoint) (hz : z ∈ polarUnitBox) : ContDiffAt ℝ 1 R (0,z) := by
    let j (u : ℝ × PolarPoint) := (p u.1,u.2.1,u.2.2.1)
    have hj : ContDiffAt ℝ 1 j (0,z) := by
      unfold j
      fun_prop (disch := assumption)
    have h := (hRadAt (z.1,z.2.1) ⟨hz.1,hz.2.1⟩).2
    have hJ₀ : j (0,z) = (p₀,z.1,z.2.1) := by simp [j,hp₀]
    rw [← hJ₀] at h
    exact h.comp (0,z) hj
  have hBox : IsCompact polarUnitBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hWeightAt (z : PolarPoint) (hz : z ∈ polarUnitBox) :
      ContDiffAt ℝ 1 (fun u : ℝ × PolarPoint => R u*u.2.2.2*g₁ u.1 u.2) (0,z) := by
    have hC (z : ℝ × ℝ) (u : ℝ) : ContDiffAt ℝ 1 c ((p₀,z),u) := (hContact z u).2.1
    have hU (z : ℝ × ℝ) (u : ℝ) : ContDiffAt ℝ 1 U ((p₀,z),u) ∧ U ((p₀,z),u) ≠ 0 := by
      have hU₀ : U ((p₀,z),u) = G := (hContact z u).2.2.2.1
      exact ⟨(hContact z u).2.2.1,hU₀ ▸ hG.ne'⟩
    have hFactors := fixed_interval_polar_factors_at_contact (J := √H*√D) ha hS
      (mul_ne_zero (sqrt_ne_zero'.mpr hH) (sqrt_ne_zero'.mpr hD))
      (fun z _ u _ => hFSmooth z u) (fun z _ u => hF₀ z u)
      (fun z _ u _ => hC z u) (fun z _ u _ => hU z u) z hz
    let j (u : ℝ × PolarPoint) := (p u.1,u.2)
    have hJ : ContDiffAt ℝ 1 j (0,z) := by unfold j; fun_prop (disch := assumption)
    have hj₀ : j (0,z) = (p₀,z) := by simp [j,hp₀]
    have hG' := hFactors.2.2
    rw [← hj₀] at hG'
    exact ((hRSmooth z hz).mul (by fun_prop)).mul (hG'.comp (0,z) hJ)
  let weight (t : ℝ) (z : PolarPoint) := R (t,z)*z.2.2*g₁ t z
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ polarUnitBox,
      ContDiffAt ℝ 1 (fun u : ℝ × PolarPoint => weight u.1 u.2) (t,z) :=
    hBox.eventually_forall_of_forall_eventually fun z hz => (hWeightAt z hz).eventually (by simp)
  obtain ⟨δ,hδ,hWt⟩ := Metric.mem_nhds_iff.mp hNear
  let K := Metric.closedBall (0:ℝ) (δ/2) ×ˢ polarUnitBox
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hBox
  have hCont : ContinuousOn (fun u : ℝ × PolarPoint => weight u.1 u.2) K := by
    intro u hu
    exact (hWt (closedBall_subset_ball (half_lt_self hδ) hu.1) u.2 hu.2).continuousAt.continuousWithinAt
  obtain ⟨M,hBound⟩ := hK.exists_bound_of_continuousOn hCont
  have hWeight : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ polarUnitBox, |weight t z| ≤ max M 0 := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Metric.closedBall 0 (δ/2) :=
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (x := (0:ℝ)) (half_pos hδ))
    filter_upwards [h] with t ht z hz
    exact ((Real.norm_eq_abs _).symm ▸ hBound (t,z) ⟨ht,hz⟩).trans (le_max_left _ _)
  have hResult := actual_factored_polar_sign_replacement hRoot hk hx₀ hx hStat hW₀ hW
    (hW.differentiableAt_one.hasDerivAt)
    hR₀ hRSmooth weight (le_max_right M 0) hWeight (slope := slope)
  have hRadPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ polarUnitBox, 0 < R (t,z) :=
    nhdsWithin_le_nhds (hBox.eventually_forall_of_forall_eventually
      fun z hz => ((hRSmooth z hz).continuousAt.eventually_const_lt (by rw [hR₀ z hz]; exact hr₀)))
  apply hResult.congr'
  filter_upwards [hRadPos] with t ht
  congr 1
  apply integral_congr_ae
  filter_upwards [polarUnitMeasure_ae_mem] with z hz
  have hScale : 0 ≤ R (t,z)*z.2.2 := mul_nonneg (ht z hz).le hz.2.2.1
  have hQ : (r t z*z.2.2*cos z.1/√H,r t z*z.2.2*sin z.1/√D) =
      (r t z*z.2.2) • (cos z.1/√H,sin z.1/√D) := by
    ext <;> simp [smul_eq_mul] <;> ring
  have hMix :
      c₁ t z = (R (t,z)*z.2.2) *
        mixedAverage rho ((t,k+slope*t,x (t,k+slope*t)),
          (k+slope*t-W t)*R (t,z)*z.2.2,(cos z.1/√H,sin z.1/√D)) := by
    dsimp [c₁,c,chart,polarChart,p,R]
    rw [hQ,mixed_average_factor,← mul_assoc (k+slope*t-W t) (r t z) z.2.2]
  rw [hMix,abs_mul,abs_of_nonneg hScale]
  dsimp only [weight]
  ring
end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.AngularSign
