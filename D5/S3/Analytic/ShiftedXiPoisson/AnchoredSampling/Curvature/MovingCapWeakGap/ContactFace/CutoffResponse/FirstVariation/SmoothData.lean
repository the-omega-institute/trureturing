/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SmoothData
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SmoothData
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Smooth energy, mixed and feasibility quotients and the face minimum differential. -/

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit
import Mathlib.Analysis.Calculus.TaylorIntegral
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedLocalGeometry
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

set_option maxHeartbeats 3000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]

private theorem contDiffAt_compact_interval_average
    {F : P × ℝ → ℝ} {F' : P × ℝ → P →L[ℝ] ℝ} {o : P} {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn F (closedBall o R ×ˢ Icc (0:ℝ) 1))
    (hF' : ContinuousOn F' (closedBall o R ×ˢ Icc (0:ℝ) 1))
    (hDeriv : ∀ x ∈ ball o R, ∀ a ∈ Icc (0:ℝ) 1,
      HasFDerivAt (fun y => F (y,a)) (F' (x,a)) x) :
    ContDiffAt ℝ 1 (fun x => ∫ a in Icc (0:ℝ) 1, F (x,a)) o := by
  let I := Icc (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  have hI : MeasurableSet I := measurableSet_Icc
  have hCompact := (isCompact_closedBall o R).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨C, hBound⟩ := hCompact.exists_bound_of_continuousOn hF'
  have hAeI : ∀ᵐ a ∂μ, a ∈ I := ae_restrict_mem hI
  have hFslice (x : P) (hx : x ∈ ball o R) : ContinuousOn (fun a => F (x,a)) I :=
    hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun a ha => ⟨ball_subset_closedBall hx, ha⟩)
  have hDslice (x : P) (hx : x ∈ ball o R) : ContinuousOn (fun a => F' (x,a)) I :=
    hF'.comp (continuousOn_const.prodMk continuousOn_id)
      (fun a ha => ⟨ball_subset_closedBall hx, ha⟩)
  have hDbound (a : ℝ) (ha : a ∈ I) (x : P) (hx : x ∈ ball o R) :
      ‖F' (x,a)‖ ≤ C :=
    hBound (x,a) ⟨ball_subset_closedBall hx, ha⟩
  have hConst : Integrable (fun _ : ℝ => C) μ := integrable_const C
  have hAverage (x : P) (hx : x ∈ ball o R) :
      HasFDerivAt (fun y => ∫ a, F (y,a) ∂μ) (∫ a, F' (x,a) ∂μ) x := by
    apply (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y a => F (y,a)) (F' := fun y a => F' (y,a))
      (s := ball o R) (bound := fun _ => C) (isOpen_ball.mem_nhds hx)
      ?_ ?_ ?_ ?_ hConst ?_)
    · exact mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy =>
        (hFslice y hy).aestronglyMeasurable_of_isCompact isCompact_Icc hI
    · exact (hFslice x hx).integrableOn_compact isCompact_Icc
    · exact (hDslice x hx).aestronglyMeasurable_of_isCompact isCompact_Icc hI
    · exact hAeI.mono hDbound
    · exact hAeI.mono fun a ha y hy => hDeriv y hy a ha
  have hContinuous : ContinuousOn (fun x => ∫ a, F' (x,a) ∂μ) (ball o R) := by
    intro x hx
    apply continuousWithinAt_of_dominated (bound := fun _ => C) ?_ ?_ hConst ?_
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun y hy =>
        (hDslice y hy).aestronglyMeasurable_of_isCompact isCompact_Icc hI
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun y hy =>
        hAeI.mono fun a ha => hDbound a ha y hy
    · apply hAeI.mono
      intro a ha
      have hSlice : ContinuousOn (fun y => F' (y,a)) (ball o R) :=
        hF'.comp (continuousOn_id.prodMk continuousOn_const)
          (fun y hy => ⟨ball_subset_closedBall hy, ha⟩)
      exact hSlice x hx
  have hOn : ContDiffOn ℝ 1 (fun x => ∫ a, F (x,a) ∂μ) (ball o R) := by
    rw [show (1:WithTop ℕ∞) = 0+1 by simp, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro x hx
    refine ⟨ball o R, ?_, by simp, (fun y => ∫ a, F' (y,a) ∂μ), ?_, ?_⟩
    · rw [insert_eq_of_mem hx]
      exact self_mem_nhdsWithin
    · exact fun y hy => (hAverage y hy).hasFDerivWithinAt
    · simpa only [contDiffOn_zero] using hContinuous
  exact hOn.contDiffAt (ball_mem_nhds o hR)


private theorem contDiffAt_interval_average_of_joint
    {F : P × ℝ → ℝ} {o : P}
    (hF : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 F (o,s)) :
    ContDiffAt ℝ 1 (fun x => ∫ s in (0:ℝ)..1, F (x,s)) o := by
  let N : Set (P × ℝ) := {p | ContDiffAt ℝ 1 F p}
  have hN : IsOpen N := isOpen_iff_mem_nhds.mpr fun p hp => by
    change ContDiffAt ℝ 1 F p at hp
    exact hp.eventually (by norm_num)
  obtain ⟨u,v,hu,hv,hou,hiv,hSub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := o)) (isCompact_Icc (a := (0:ℝ)) (b := 1)) hN
      (fun p hp => by
        obtain ⟨x,a⟩ := p
        obtain ⟨hx,ha⟩ := hp
        have he : x = o := Set.mem_singleton_iff.mp hx
        subst x
        exact hF a ha)
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hou (mem_singleton o)))
  let part : P →L[ℝ] P × ℝ := ContinuousLinearMap.inl ℝ P ℝ
  let F' (p : P × ℝ) := (fderiv ℝ F p).comp part
  have hC (p : P × ℝ) (hp : p ∈ closedBall o (R/2) ×ˢ Icc (0:ℝ) 1) :
      ContDiffAt ℝ 1 F p :=
    hSub ⟨hBall (closedBall_subset_ball (half_lt_self hR) hp.1), hiv hp.2⟩
  have hFcont : ContinuousOn F (closedBall o (R/2) ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => (hC p hp).continuousAt.continuousWithinAt
  have hDcont : ContinuousOn F' (closedBall o (R/2) ×ˢ Icc (0:ℝ) 1) := by
    intro p hp
    exact (((ContinuousLinearMap.compL ℝ P (P × ℝ) ℝ).flip part).continuous.continuousAt.comp
      ((hC p hp).continuousAt_fderiv (by norm_num))).continuousWithinAt
  have hDeriv (x : P) (hx : x ∈ ball o (R/2)) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      HasFDerivAt (fun y => F (y,a)) (F' (x,a)) x := by
    have hIn : HasFDerivAt (fun y : P => (y,a)) part x := by
      convert (part.hasFDerivAt (x := x)).add_const ((0,a) : P × ℝ) using 1
      ext <;> simp [part]
    exact ((hC (x,a) ⟨ball_subset_closedBall hx,ha⟩).differentiableAt
      (by norm_num)).hasFDerivAt.comp x hIn
  have hAvg := contDiffAt_compact_interval_average (half_pos hR) hFcont hDcont hDeriv
  simpa only [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc] using hAvg


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactFace.UpperFaceMinimum

abbrev ChartParameter := Param × ℝ × (ℝ × ℝ)

def sampleBase (p : ChartParameter) : CapRotation :=
  (p.1.1,p.1.2.1,p.1.2.2,p.1.2.2)

def sampleSegment (p : ChartParameter × ℝ) : CapRotation :=
  sampleBase p.1 + p.2 • (p.1.2.1 • sampleInclusion p.1.2.2)

def sampleDisplacement (p : ChartParameter × ℝ) : CapRotation :=
  sampleInclusion p.1.2.2

theorem actual_energy_has_smooth_hessian_average {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) (q : ℝ × ℝ) :
    ContDiffAt ℝ 1 (fun p : ChartParameter =>
      ∫ s in (0:ℝ)..1, (1-s) *
        fderiv ℝ (fderiv ℝ (referenceEnergy rho)) (sampleSegment (p,s))
          (sampleDisplacement (p,s)) (sampleDisplacement (p,s))) ((0,k,k,k),0,q) := by
  refine contDiffAt_interval_average_of_joint
    (F := fun p : ChartParameter × ℝ => (1-p.2) *
      fderiv ℝ (fderiv ℝ (referenceEnergy rho)) (sampleSegment p)
        (sampleDisplacement p) (sampleDisplacement p)) ?_
  intro s hs
  let o : ChartParameter × ℝ := (((0,k,k,k),0,q),s)
  have hSegment : ContDiffAt ℝ 1 sampleSegment o := by
    unfold sampleSegment sampleBase
    fun_prop
  have hSegment_zero : sampleSegment o = (0,k,(k,k),(k,k)) := by
    simp [sampleSegment,sampleBase,o]
  have hDirection : ContDiffAt ℝ 1 sampleDisplacement o := by
    unfold sampleDisplacement
    fun_prop
  have hEnergy : ContDiffAt ℝ 3 (referenceEnergy rho) (sampleSegment o) := by
    rw [hSegment_zero]
    exact referenceSmooth hRho hk
  have hHessian : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (referenceEnergy rho))) (sampleSegment o) :=
    (hEnergy.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hS : ContDiffAt ℝ 1 (fun p : ChartParameter × ℝ => 1-p.2) o := by fun_prop
  exact hS.mul (((hHessian.comp o hSegment).clm_apply hDirection).clm_apply hDirection)

theorem actual_mixed_has_smooth_derivative_average {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) (q : ℝ × ℝ) :
    ContDiffAt ℝ 1 (fun p : ChartParameter =>
      ∫ s in (0:ℝ)..1,
        fderiv ℝ (capRotationMixed rho) (sampleSegment (p,s))
          (sampleDisplacement (p,s))) ((0,k,k,k),0,q) := by
  refine contDiffAt_interval_average_of_joint
    (F := fun p : ChartParameter × ℝ => fderiv ℝ (capRotationMixed rho)
      (sampleSegment p) (sampleDisplacement p)) ?_
  intro s hs
  let o : ChartParameter × ℝ := (((0,k,k,k),0,q),s)
  have hSegment : ContDiffAt ℝ 1 sampleSegment o := by
    unfold sampleSegment sampleBase
    fun_prop
  have hSegment_zero : sampleSegment o = (0,k,(k,k),(k,k)) := by
    simp [sampleSegment,sampleBase,o]
  have hDirection : ContDiffAt ℝ 1 sampleDisplacement o := by
    unfold sampleDisplacement
    fun_prop
  have hMixed : ContDiffAt ℝ 3 (capRotationMixed rho) (sampleSegment o) := by
    rw [hSegment_zero]
    exact cap_rotation_smooth hRho hk
  exact (((hMixed.fderiv_right (m := 1) (by norm_num)).comp o hSegment).clm_apply hDirection)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scaled_increment_eq_derivative_average {f : E → ℝ} {x q : E} {d : ℝ}
    (hd : d ≠ 0) (hSmooth : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (x+s • (d • q))) :
    (f (x+d • q)-f x)/d = ∫ s in (0:ℝ)..1, fderiv ℝ f (x+s • (d • q)) q := by
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (n := 0) (f := f) (x := x) (y := d • q) hSmooth
  simp only [Nat.zero_add,Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,
    pow_zero,iteratedFDeriv_zero_apply,smul_eq_mul] at hTaylor
  rw [hTaylor, add_sub_cancel_left]
  change (∫ s in (0:ℝ)..1,
    (iteratedFDeriv ℝ 1 f (x+s • (d • q))) (fun _ => d • q))/d = _
  simp_rw [iteratedFDeriv_one_apply,ContinuousLinearMap.map_smul,smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hd]


open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactFace.ReflectedLocalGeometry

theorem full_chart_quotients_match_averages {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) (q₀ : ℝ × ℝ) :
    ∀ᶠ p : ChartParameter in 𝓝 ((0,k,k,k),0,q₀),
      let t := p.1.1
      let w := p.1.2.1
      let x := p.1.2.2
      let d := p.2.1
      let q := p.2.2
      d ≠ 0 → movingGradient rho ((t,w),x) = 0 →
        normalizedReferenceExcess rho w (t,x,x+d • q)/d^2 =
          (∫ s in (0:ℝ)..1, (1-s) *
            fderiv ℝ (fderiv ℝ (referenceEnergy rho)) (sampleSegment (p,s))
              (sampleDisplacement (p,s)) (sampleDisplacement (p,s))) ∧
        scaledRotatedMixed rho w (t,x,x+d • q)/d =
          ∫ s in (0:ℝ)..1,
            fderiv ℝ (capRotationMixed rho) (sampleSegment (p,s)) (sampleDisplacement (p,s)) := by
  let o : ChartParameter := ((0,k,k,k),0,q₀)
  let b₀ : CapRotation := (0,k,(k,k),(k,k))
  let N : Set CapRotation :=
    {p | ContDiffAt ℝ 3 (referenceEnergy rho) p ∧ ContDiffAt ℝ 3 (capRotationMixed rho) p}
  have hN : IsOpen N :=
    isOpen_iff_mem_nhds.mpr fun _ hp => (hp.1.eventually (by norm_num)).and (hp.2.eventually (by norm_num))
  have hBase : b₀ ∈ N := ⟨referenceSmooth hRho hk,cap_rotation_smooth hRho hk⟩
  have hSegment : Continuous sampleSegment := by unfold sampleSegment sampleBase; fun_prop
  obtain ⟨u,v,hu,_,hou,hiv,hSub⟩ := generalized_tube_lemma (isCompact_singleton (x := o))
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) (hN.preimage hSegment) (by
      rintro ⟨p,s⟩ ⟨hp,hs⟩
      have he : p = o := mem_singleton_iff.mp hp
      subst p
      change sampleSegment (o,s) ∈ N
      simpa [sampleSegment,sampleBase,o,b₀] using hBase)
  have hNear : ∀ᶠ p in 𝓝 o, ∀ s ∈ Icc (0:ℝ) 1, sampleSegment (p,s) ∈ N :=
    mem_of_superset (hu.mem_nhds (hou (mem_singleton o))) fun p hp s hs => hSub ⟨hp,hiv hs⟩
  have hProjection : Tendsto (Prod.fst : ChartParameter → Param) (𝓝 o) (𝓝 (0,k,k,k)) :=
    continuous_fst.continuousAt
  have hGradient := hProjection.eventually (reference_sample_derivative_zero hRho hk)
  obtain ⟨_,hSep,hSep₀,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk
  have hSepNear := hProjection.eventually (hSep.continuousAt.eventually (Ioi_mem_nhds hSep₀))
  filter_upwards [hNear,hGradient,hSepNear] with p hP hG hsep
  dsimp only
  intro hd hStat
  let x := sampleBase p
  let q := sampleInclusion p.2.2
  have hZero : fderiv ℝ (referenceEnergy rho) x q = 0 := by
    have heq := congrArg (fun m : (ℝ × ℝ) →L[ℝ] ℝ => m p.2.2) (hG hStat)
    simpa [x, q, sampleBase] using heq
  have hE₀ : referenceEnergy rho x = 0 := by
    simp [x,sampleBase,referenceEnergy,normalizedReferenceExcess,mul_comm]
  have hC₀ : capRotationMixed rho x = 0 := by
    exact scaled_rotated_mixed_at_ref hsep
  have hSmooth (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    hP s hs
  have hInc : x + p.2.1 • q =
      (p.1.1,p.1.2.1,p.1.2.2,p.1.2.2+p.2.1 • p.2.2) := by
    simp [x,q,sampleBase,sampleInclusion]
  have hTaylorE := map_add_eq_sum_add_integral_iteratedFDeriv
    (n := 1) (f := referenceEnergy rho) (x := x) (y := p.2.1 • q)
    (fun s hs => ((hSmooth s hs).1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)))
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hTaylorE
  simp only [Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,inv_one,one_mul,pow_one,
    iteratedFDeriv_zero_apply,iteratedFDeriv_one_apply,ContinuousLinearMap.map_smul,
    hZero,smul_zero,add_zero,smul_eq_mul,iteratedFDeriv_two_apply,
    intervalIntegral.integral_const_mul] at hTaylorE
  have hTaylorC := scaled_increment_eq_derivative_average
    (f := capRotationMixed rho) (x := x) (q := q) (d := p.2.1) hd
    (fun s hs => (hSmooth s hs).2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
  constructor
  · change referenceEnergy rho (p.1.1,p.1.2.1,p.1.2.2,p.1.2.2+p.2.1 • p.2.2)/p.2.1^2 = _
    simp only [mul_zero,add_zero] at hTaylorE
    rw [← hInc, hTaylorE, hE₀, zero_add]
    change (∫ s in (0:ℝ)..1, (1-s) *
      iteratedFDeriv ℝ 2 (referenceEnergy rho) (x+s • (p.2.1 • q)) (fun _ => p.2.1 • q))/p.2.1^2 = _
    simp_rw [iteratedFDeriv_two_apply,ContinuousLinearMap.map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hfactor (s : ℝ) :
        (1-s) * (p.2.1 * (p.2.1 * fderiv ℝ (fderiv ℝ (referenceEnergy rho))
          (x+s • (p.2.1 • q)) q q)) =
        p.2.1^2 * ((1-s) * fderiv ℝ (fderiv ℝ (referenceEnergy rho))
          (x+s • (p.2.1 • q)) q q) := by ring
    rw [show (∫ s in (0:ℝ)..1, (1-s) *
        (p.2.1 * (p.2.1 * fderiv ℝ (fderiv ℝ (referenceEnergy rho))
          (x+s • (p.2.1 • q)) q q))) =
        p.2.1^2 * (∫ s in (0:ℝ)..1, (1-s) * fderiv ℝ (fderiv ℝ (referenceEnergy rho))
          (x+s • (p.2.1 • q)) q q) from by
        simp_rw [hfactor,intervalIntegral.integral_const_mul],
      mul_div_cancel_left₀ _ (pow_ne_zero _ hd)]
    rfl
  · change capRotationMixed rho (p.1.1,p.1.2.1,p.1.2.2,p.1.2.2+p.2.1 • p.2.2)/p.2.1 = _
    rw [← hInc]
    simpa only [hC₀,sub_zero,sampleSegment,sampleDisplacement,x,q] using hTaylorC


theorem contact_gap_ratio_smooth_extension
    {k : ℝ} {G : ℝ × ℝ → ℝ} {W : ℝ → ℝ}
    (hG : ContDiffAt ℝ 2 G (0,k)) (hW : ContDiffAt ℝ 1 W 0) (hW₀ : W 0 = k)
    (hZero : ∀ᶠ t in 𝓝 0, G (t,W t) = 0) :
    ∃ τ : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 τ (0,k) ∧
      τ (0,k) = fderiv ℝ G (0,k) (0,1) ∧
      ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → G p/(p.2-W p.1) = τ p := by
  let b : ℝ × ℝ := (0,k)
  let e : ℝ × ℝ := (0,1)
  let path (r : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
    (r.1.1,W r.1.1) + r.2 • ((r.1.2-W r.1.1) • e)
  let τ (p : ℝ × ℝ) := ∫ s in (0:ℝ)..1, (fderiv ℝ G (path (p,s))) e
  have hb (s : ℝ) : path (b,s) = b := by simp [path,b,hW₀]
  have hc (s : ℝ) : ContDiffAt ℝ 1 path (b,s) := by
    have hp : ContDiffAt ℝ 1 (fun r : (ℝ × ℝ) × ℝ => r.1.1) (b,s) := by fun_prop
    have hw : ContDiffAt ℝ 1 (fun r : (ℝ × ℝ) × ℝ => W r.1.1) (b,s) := hW.comp (b,s) hp
    unfold path
    fun_prop (disch := assumption)
  refine ⟨τ,?_,?_,?_⟩
  · refine contDiffAt_interval_average_of_joint
      (F := fun r : (ℝ × ℝ) × ℝ => fderiv ℝ G (path r) e) ?_
    intro s _
    have hs : ContDiffAt ℝ 1 (fderiv ℝ G) (path (b,s)) := by
      rw [hb]
      exact hG.fderiv_right (by norm_num)
    exact (hs.comp _ (hc s)).clm_apply contDiffAt_const
  · simp [τ,hb,b,e]
  · have hN (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
        ∀ᶠ r in 𝓝 (b,s), ContDiffAt ℝ 2 G (path r) :=
      (hc s).continuousAt.eventually (by rw [hb]; exact hG.eventually (by norm_num))
    let N : Set ((ℝ × ℝ) × ℝ) := {r | ContDiffAt ℝ 2 G (path r)}
    have hTube : N ∈ (𝓝 b) ×ˢ (𝓝ˢ (Icc (0:ℝ) 1)) :=
      isCompact_Icc.mem_prod_nhdsSet_of_forall (fun s hs => by
        rw [← nhds_prod_eq]
        exact hN s hs)
    rcases mem_prod_iff.mp hTube with ⟨U,hU,V,hV,hUV⟩
    have hV' : Icc (0:ℝ) 1 ⊆ V := subset_of_mem_nhdsSet hV
    have ht : Tendsto Prod.fst (𝓝 b) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [hU, ht.eventually hZero] with p hp hz
    intro hd
    have hSmooth (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
        ContDiffAt ℝ 1 G ((p.1,W p.1) + s • ((p.2-W p.1) • e)) :=
      by
        have hLocal : (p,s) ∈ N := hUV ⟨hp,hV' hs⟩
        change ContDiffAt ℝ 2 G (path (p,s)) at hLocal
        exact hLocal.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have h := scaled_increment_eq_derivative_average (f := G) (x := (p.1,W p.1))
      (q := e) (d := p.2-W p.1) (sub_ne_zero.mpr hd) hSmooth
    have hend : (p.1,W p.1) + (p.2-W p.1) • e = p := by
      ext <;> simp [e,sub_eq_add_neg] <;> ring
    rw [hend,hz,sub_zero] at h
    exact h


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction MovingCapWeakGap.ContactDeficit

private theorem stationary_inverse_cube_quotient {A b k d u : ℝ}
    (hk : k ≠ 0) (hd : d ≠ 0) (hs : k+d*u ≠ 0) (hBalance : 2*A*k^5 = 3*b) :
    (A*((k+d*u)^2-k^2)+b/(k+d*u)^3-b/k^3)/d^2 =
      let z := d*u/k
      A*u^2*(3*z^3+15*z^2+25*z+15)/(3*(1+z)^3) := by
  have hb : b = 2*A*k^5/3 := by linarith only [hBalance]
  have hz : 1+d*u/k ≠ 0 := by
    rw [← div_self hk, ← add_div]
    exact div_ne_zero hs hk
  dsimp only
  rw [hb]
  field_simp [hk, hd, hs, hz]
  <;> ring


open MovingCapWeakGap.ContactProfile
open FixedCapAnchorRadial FixedCapWeakGap

private theorem zero_scale_normalized_energy_rational_extension
    {rho k w d : ℝ} {q : ℝ × ℝ} (hRho : rho ∈ Ioo 0 1)
    (hk : k ≠ 0) (hd : d ≠ 0) (hs : k+d*q.1 ≠ 0)
    (hBalance : 2 * anchorScaleCoefficient rho 1 * k^5 = 3 * leadingGap rho 1) :
    normalizedReferenceExcess rho w (0,(k,w),(k,w)+d • q)/d^2 =
      let z := d*q.1/k
      anchorScaleCoefficient rho 1 * q.1^2*(3*z^3+15*z^2+25*z+15)/(3*(1+z)^3)
        + radialCoefficient rho rho 1 * q.2^2 := by
  let A := anchorScaleCoefficient rho 1
  let b := leadingGap rho 1
  let D := radialCoefficient rho rho 1
  let x : ℝ × ℝ := (k,w)
  let z := d*q.1/k
  let f := A*q.1^2*(3*z^3+15*z^2+25*z+15)/(3*(1+z)^3)
  change normalizedReferenceExcess rho w (0,x,x+d • q)/d^2 = f + D*q.2^2
  have hE : normalizedReferenceExcess rho w (0,x,x+d • q) =
      (A*((k+d*q.1)^2-k^2)+b/(k+d*q.1)^3-b/k^3) + d^2*(D*q.2^2) := by
    unfold normalizedReferenceExcess
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,add_zero]
    rw [moving_joint_profile_zero hRho,moving_joint_profile_zero hRho]
    simp [x, A, b, D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hE,add_div,stationary_inverse_cube_quotient hk hd hs hBalance]
  rw [mul_comm (d^2),mul_div_cancel_right₀ _ (pow_ne_zero _ hd)]



noncomputable def energyAverage (rho : ℝ) (p : ChartParameter) : ℝ :=
  ∫ s in (0:ℝ)..1, (1-s) *
    fderiv ℝ (fderiv ℝ (referenceEnergy rho)) (sampleSegment (p,s))
      (sampleDisplacement (p,s)) (sampleDisplacement (p,s))

theorem energy_average_at_contact {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (q : ℝ × ℝ) :
    energyAverage rho ((0,k,k,k),0,q) =
      5*anchorScaleCoefficient rho 1*q.1^2+radialCoefficient rho rho 1*q.2^2 := by
  obtain ⟨hρ,_,_,_,hk₀,hBalance,_,_,x,hx₀,hx,hStat,_,_⟩ := moving_stationary_branch hRoot hk
  have hG : movingGradient rho ((0,k),(k,k)) = 0 := by
    have hAt := Filter.Eventually.self_of_nhds hStat
    simpa only [hx₀] using hAt
  let j (d : ℝ) : ChartParameter := ((0,k,k,k),d,q)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let rat (d : ℝ) :=
    let z := d*q.1/k
    A*q.1^2*(3*z^3+15*z^2+25*z+15)/(3*(1+z)^3)+D*q.2^2
  have hj : ContinuousAt j (0:ℝ) := by unfold j; fun_prop
  have hEnergy : ContinuousAt (fun d => energyAverage rho (j d)) (0:ℝ) :=
    (actual_energy_has_smooth_hessian_average hρ hk₀.ne' q).continuousAt.comp_of_eq hj rfl
  have hRat : ContinuousAt rat 0 := by
    unfold rat
    fun_prop (disch := simp)
  have hj' := hj.tendsto.eventually (full_chart_quotients_match_averages hρ hk₀.ne' q)
  have hS : ∀ᶠ d : ℝ in 𝓝 0, k+d*q.1 ≠ 0 := by
    exact (show Continuous (fun d : ℝ => k+d*q.1) by fun_prop).continuousAt.eventually_ne
      (by simpa using hk₀.ne')
  have hEq : (fun d => energyAverage rho (j d)) =ᶠ[𝓝[≠] (0:ℝ)] rat := by
    filter_upwards [hj'.filter_mono nhdsWithin_le_nhds, hS.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with d hd hs hdn
    have hd' : d ≠ 0 := hdn
    exact ((hd hd' hG).1).symm.trans
      (zero_scale_normalized_energy_rational_extension hρ hk₀.ne' hd' hs hBalance)
  have hLim : energyAverage rho (j 0) = rat 0 :=
    tendsto_nhds_unique hEnergy.continuousWithinAt
      (hRat.continuousWithinAt.congr' hEq.symm)
  change energyAverage rho (j 0) = _
  rw [hLim]
  simp [rat,A,D]
  ring


open Filter Set Asymptotics
open scoped Topology ContDiff

private theorem stable_face_minimum_first_order {P X I : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : Filter I} {p : I → P} {p₀ : P} {x : I → X} {x₀ : X}
    {F : P × X → ℝ} {D : (P × X) →L[ℝ] ℝ}
    (hp : Tendsto p L (𝓝 p₀)) (hx : Tendsto x L (𝓝 x₀))
    (hDiff : HasStrictFDerivAt F D (p₀,x₀))
    (hMin : ∀ᶠ i in L, F (p i,x i) ≤ F (p i,x₀) ∧ F (p₀,x₀) ≤ F (p₀,x i)) :
    (fun i => F (p i,x i)-F (p₀,x₀)-D (p i-p₀,0)) =o[L] fun i => p i-p₀ := by
  have hpx : Tendsto (fun i => (p i,x i)) L (𝓝 (p₀,x₀)) := hp.prodMk_nhds hx
  have hpx₀ : Tendsto (fun i => (p i,x₀)) L (𝓝 (p₀,x₀)) := hp.prodMk_nhds tendsto_const_nhds
  have hp₀x : Tendsto (fun i => (p₀,x i)) L (𝓝 (p₀,x₀)) := tendsto_const_nhds.prodMk_nhds hx
  have hBelow := hDiff.isLittleO.comp_tendsto (hpx.prodMk_nhds hp₀x)
  have hAbove := hDiff.isLittleO.comp_tendsto (hpx₀.prodMk_nhds tendsto_const_nhds)
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [hMin,hBelow.bound hε,hAbove.bound hε] with i hM hs ht
  change ‖F (p i,x i)-F (p₀,x i)-D ((p i,x i)-(p₀,x i))‖ ≤
    ε*‖(p i,x i)-(p₀,x i)‖ at hs
  change ‖F (p i,x₀)-F (p₀,x₀)-D ((p i,x₀)-(p₀,x₀))‖ ≤
    ε*‖(p i,x₀)-(p₀,x₀)‖ at ht
  rw [Prod.sub_def,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs] at hs ht
  rw [abs_le] at hs ht
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [hs.1,hM.2],by linarith only [ht.2,hM.1]⟩


private theorem affine_contact_face_minimum_first_order {P I : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L : Filter I} {p : I → P} {p₀ : P} {u : I → ℝ}
    {E : P × (ℝ × ℝ) → ℝ} {τ : P → ℝ} {H D : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hτ₀ : τ p₀ = 1)
    (hτ : ContDiffAt ℝ 1 τ p₀)
    (hE : ContDiffAt ℝ 1 E (p₀,(D/(H+D),-H/(H+D))))
    (hBase : ∀ z : ℝ × ℝ, E (p₀,z) = H*z.1^2+D*z.2^2)
    (hp : Tendsto p L (𝓝 p₀)) (hu : Tendsto u L (𝓝 (D/(H+D))))
    (hMin : ∀ᶠ i in L,
      E (p i,(u i,u i-τ (p i))) ≤ E (p i,(D/(H+D),D/(H+D)-τ (p i)))) :
    let F (r : P × ℝ) := E (r.1,(r.2,r.2-τ r.1))
    (fun i => E (p i,(u i,u i-τ (p i)))-H*D/(H+D)-
      fderiv ℝ F (p₀,D/(H+D)) (p i-p₀,0)) =o[L] fun i => p i-p₀ := by
  let a := D/(H+D)
  let face (r : P × ℝ) := (r.1,(r.2,r.2-τ r.1))
  let F := E ∘ face
  have hd : 0 < H+D := add_pos hH hD
  have he : a-1 = -H/(H+D) := by
    dsimp [a]
    field_simp [hd.ne']
    ring
  have hFace : ContDiffAt ℝ 1 face (p₀,a) := by
    have hp := (contDiffAt_fst : ContDiffAt ℝ 1 (Prod.fst : P × ℝ → P) (p₀,a))
    have hu := (contDiffAt_snd : ContDiffAt ℝ 1 (Prod.snd : P × ℝ → ℝ) (p₀,a))
    exact hp.prodMk (hu.prodMk (hu.sub (hτ.comp (p₀,a) hp)))
  have hE' : ContDiffAt ℝ 1 E (face (p₀,a)) := by
    simpa only [face,Prod.fst,Prod.snd,hτ₀,he] using hE
  have hF : ContDiffAt ℝ 1 F (p₀,a) := hE'.comp (p₀,a) hFace
  have hLevel (v : ℝ) : F (p₀,v) = H*D/(H+D)+(H+D)*(v-a)^2 := by
    change E (p₀,(v,v-τ p₀)) = _
    rw [hBase,hτ₀]
    dsimp [a]
    field_simp [hd.ne']
    ring
  have h₀ : F (p₀,a) = H*D/(H+D) := by simp [hLevel]
  have hmin : ∀ᶠ i in L, F (p i,u i) ≤ F (p i,a) ∧ F (p₀,a) ≤ F (p₀,u i) := by
    filter_upwards [hMin] with i hi
    refine ⟨hi,?_⟩
    rw [h₀,hLevel]
    exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))
  have h := stable_face_minimum_first_order hp hu (hF.hasStrictFDerivAt (by norm_num)) hmin
  rw [h₀] at h
  exact h


theorem actual_scaled_face_mass_level_first_order
    {I : Type*} {l : Filter I} {rho k R : ℝ} {p : I → ℝ × ℝ} {m : I → ℝ}
    {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) (hR : 0 < R)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 1 x (0,k))
    (hτ₀ : τ (0,k) = 1) (hτ : ContDiffAt ℝ 1 τ (0,k))
    (hp : Tendsto p l (𝓝 (0,k))) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let d (p : ℝ × ℝ) := p.2-W p.1
    let E (p : ℝ × ℝ) (r : ℝ) := normalizedReferenceExcess rho p.2 (p.1,x p,(r,r))
    let chart (p : ℝ × ℝ) (q : ℝ × ℝ) : ChartParameter := ((p.1,p.2,x p),d p,q)
    let F (z : (ℝ × ℝ) × ℝ) := energyAverage rho (chart z.1 (z.2,z.2-τ z.1))
    (∀ᶠ i in l, d (p i) ≠ 0 ∧ movingGradient rho (p i,x (p i)) = 0 ∧
      ((x (p i)).2-(x (p i)).1)/d (p i) = τ (p i) ∧
      IsMinOn (E (p i)) (Icc (k-R) (k+R)) (m i)) →
    Tendsto (fun i => (m i-(x (p i)).1)/d (p i)) l (𝓝 (D/(H+D))) →
    (fun i => E (p i) (m i)/(d (p i))^2 - H*D/(H+D) -
      fderiv ℝ F ((0,k),D/(H+D)) (p i-(0,k),0)) =o[l] fun i => p i-(0,k) := by
  intro H D d E chart F hData hu
  let a := D/(H+D)
  let q₀ : ℝ × ℝ := (a,-H/(H+D))
  let u (i : I) := (m i-(x (p i)).1)/d (p i)
  let P (z : (ℝ × ℝ) × (ℝ × ℝ)) := chart z.1 z.2
  let G (z : (ℝ × ℝ) × (ℝ × ℝ)) := energyAverage rho (P z)
  obtain ⟨hρ,hA,_,hD,hk₀,_,_,_,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hD' : 0 < D := hD
  have hd : 0 < H+D := add_pos hH hD'
  have ha : a-1 = q₀.2 := by
    dsimp [a,q₀]
    field_simp [hd.ne']
    ring
  have hP (q : ℝ × ℝ) : ContDiffAt ℝ 1 P ((0,k),q) := by
    have hT : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1) ((0,k),q) := by fun_prop
    have hW' : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × (ℝ × ℝ) => W z.1.1) ((0,k),q) :=
      hW.comp ((0,k),q) hT
    have hX : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × (ℝ × ℝ) => x z.1) ((0,k),q) :=
      hx.comp ((0,k),q) contDiffAt_fst
    unfold P chart d
    fun_prop (disch := assumption)
  have hP₀ (q : ℝ × ℝ) : P ((0,k),q) = ((0,k,k,k),0,q) := by
    simp [P,chart,d,hx₀,hW₀]
  have hG : ContDiffAt ℝ 1 G ((0,k),q₀) := by
    have hAverage : ContDiffAt ℝ 1 (energyAverage rho) (P ((0,k),q₀)) := by
      rw [hP₀]
      exact actual_energy_has_smooth_hessian_average hρ hk₀.ne' q₀
    exact hAverage.comp ((0,k),q₀) (hP q₀)
  have hBase (z : ℝ × ℝ) : G ((0,k),z) = H*z.1^2+D*z.2^2 := by
    unfold G
    rw [hP₀]
    exact energy_average_at_contact hRoot hk z
  have hτi : Tendsto (fun i => τ (p i)) l (𝓝 (1:ℝ)) :=
    hτ₀ ▸ hτ.continuousAt.tendsto.comp hp
  have hqM : Tendsto (fun i => (u i,u i-τ (p i))) l (𝓝 q₀) := by
    change Tendsto _ l (𝓝 (a,q₀.2))
    rw [← ha]
    exact hu.prodMk_nhds (hu.sub hτi)
  have hqC : Tendsto (fun i => (a,a-τ (p i))) l (𝓝 q₀) := by
    change Tendsto _ l (𝓝 (a,q₀.2))
    rw [← ha]
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.sub hτi)
  have hChartM := ((hP q₀).continuousAt.tendsto.comp (hp.prodMk_nhds hqM)).eventually
    (by rw [hP₀]; exact full_chart_quotients_match_averages hρ hk₀.ne' q₀)
  have hChartC := ((hP q₀).continuousAt.tendsto.comp (hp.prodMk_nhds hqC)).eventually
    (by rw [hP₀]; exact full_chart_quotients_match_averages hρ hk₀.ne' q₀)
  let r (i : I) := (x (p i)).1 + d (p i)*a
  have hr : Tendsto r l (𝓝 k) := by
    dsimp [r]
    have hfun : ContinuousAt (fun p => (x p).1 + d p*a) (0,k) := by
      unfold d
      fun_prop (disch := exact hx.continuousAt)
    simpa [Function.comp_def,d,hW₀,hx₀] using hfun.tendsto.comp hp
  have hrMem := hr.eventually (Icc_mem_nhds (by linarith : k-R < k) (by linarith : k < k+R))
  have hA (i : I) (v : ℝ) (hn : d (p i) ≠ 0)
      (hτp : ((x (p i)).2-(x (p i)).1)/d (p i) = τ (p i)) :
      x (p i) + d (p i) • (v,v-τ (p i)) =
        ((x (p i)).1+d (p i)*v,(x (p i)).1+d (p i)*v) := by
    have := (div_eq_iff hn).mp hτp
    apply Prod.ext
    · rfl
    · change (x (p i)).2+d (p i)*(v-τ (p i)) = _
      linarith only [this, mul_comm (d (p i)) (τ (p i))]
  have hEq : ∀ᶠ i in l, G (p i,(u i,u i-τ (p i))) = E (p i) (m i)/(d (p i))^2 ∧
      G (p i,(a,a-τ (p i))) = E (p i) (r i)/(d (p i))^2 := by
    filter_upwards [hData,hChartM,hChartC] with i ⟨hn,hs,hτp,_⟩ hm hC
    have hQm := (hm hn hs).1.symm
    have hQc := (hC hn hs).1.symm
    change energyAverage rho (chart (p i) (u i,u i-τ (p i))) =
      normalizedReferenceExcess rho (p i).2 ((p i).1,x (p i),
        x (p i) + d (p i) • (u i,u i-τ (p i)))/(d (p i))^2 at hQm
    change energyAverage rho (chart (p i) (a,a-τ (p i))) =
      normalizedReferenceExcess rho (p i).2 ((p i).1,x (p i),
        x (p i) + d (p i) • (a,a-τ (p i)))/(d (p i))^2 at hQc
    have hM : (x (p i)).1+d (p i)*u i = m i := by
      dsimp [u]
      rw [mul_comm, div_mul_cancel₀ _ hn]
      ring
    rw [hA i (u i) hn hτp,hM] at hQm
    rw [hA i a hn hτp] at hQc
    exact ⟨hQm,hQc⟩
  have hMin : ∀ᶠ i in l, G (p i,(u i,u i-τ (p i))) ≤ G (p i,(a,a-τ (p i))) := by
    filter_upwards [hData,hEq,hrMem] with i ⟨_,_,_,hm⟩ heq hr
    rw [heq.1,heq.2]
    exact div_le_div_of_nonneg_right (hm hr) (sq_nonneg _)
  have he := affine_contact_face_minimum_first_order hH hD' hτ₀ hτ hG hBase hp hu hMin
  apply he.congr' ?_ EventuallyEq.rfl
  filter_upwards [hEq] with i hi
  change G (p i,(u i,u i-τ (p i))) - H*D/(H+D) -
      fderiv ℝ F ((0,k),a) (p i-(0,k),0) = _
  rw [hi.1]


open JointDirectionReduction MovingCapWeakGap.ContactBranchSmallExcess Real
noncomputable def mixedAverage (rho : ℝ) (p : ChartParameter) : ℝ :=
  ∫ s in (0:ℝ)..1, fderiv ℝ (capRotationMixed rho) (sampleSegment (p,s))
    (sampleDisplacement (p,s))

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
