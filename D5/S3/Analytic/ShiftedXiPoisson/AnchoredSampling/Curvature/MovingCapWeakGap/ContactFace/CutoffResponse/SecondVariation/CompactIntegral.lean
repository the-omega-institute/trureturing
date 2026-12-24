/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CompactIntegral
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Smooth parameter integrals over compact support. -/

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

variable {P E X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}

private theorem contDiffAt_compact_general_average
    {F : P × X → E} {F' : P × X → P →L[ℝ] E} {o : P} {R : ℝ} (hR : 0 < R)
    (hK : IsCompact K) (hKm : MeasurableSet K) (hSupport : ∀ᵐ x ∂μ, x ∈ K)
    (hF : ContinuousOn F (closedBall o R ×ˢ K))
    (hF' : ContinuousOn F' (closedBall o R ×ˢ K))
    (hDeriv : ∀ x ∈ ball o R, ∀ a ∈ K,
      HasFDerivAt (fun y => F (y,a)) (F' (x,a)) x) :
    ContDiffAt ℝ 1 (fun x => ∫ a, F (x,a) ∂μ) o ∧
      ∀ᶠ x in 𝓝 o, HasFDerivAt (fun y => ∫ a, F (y,a) ∂μ)
        (∫ a, F' (x,a) ∂μ) x := by
  have hMu := Measure.restrict_eq_self_of_ae_mem hSupport
  have hCompact := (isCompact_closedBall o R).prod hK
  obtain ⟨C, hBound⟩ := hCompact.exists_bound_of_continuousOn hF'
  have hFslice (x : P) (hx : x ∈ ball o R) : ContinuousOn (fun a => F (x,a)) K :=
    hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun a ha => ⟨ball_subset_closedBall hx, ha⟩)
  have hDslice (x : P) (hx : x ∈ ball o R) : ContinuousOn (fun a => F' (x,a)) K :=
    hF'.comp (continuousOn_const.prodMk continuousOn_id)
      (fun a ha => ⟨ball_subset_closedBall hx, ha⟩)
  have hDbound (a : X) (ha : a ∈ K) (x : P) (hx : x ∈ ball o R) :
      ‖F' (x,a)‖ ≤ C :=
    hBound (x,a) ⟨ball_subset_closedBall hx, ha⟩
  have hConst : Integrable (fun _ : X => C) μ := integrable_const C
  have hAverage (x : P) (hx : x ∈ ball o R) :
      HasFDerivAt (fun y => ∫ a, F (y,a) ∂μ) (∫ a, F' (x,a) ∂μ) x := by
    apply (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y a => F (y,a)) (F' := fun y a => F' (y,a))
      (s := ball o R) (bound := fun _ => C) (isOpen_ball.mem_nhds hx)
      ?_ ?_ ?_ ?_ hConst ?_)
    · exact mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => by
        rw [← hMu]
        exact (hFslice y hy).aestronglyMeasurable_of_isCompact hK hKm
    · rw [← hMu]
      exact (hFslice x hx).integrableOn_compact hK
    · rw [← hMu]
      exact (hDslice x hx).aestronglyMeasurable_of_isCompact hK hKm
    · exact hSupport.mono hDbound
    · exact hSupport.mono fun a ha y hy => hDeriv y hy a ha
  have hContinuous : ContinuousOn (fun x => ∫ a, F' (x,a) ∂μ) (ball o R) := by
    intro x hx
    apply continuousWithinAt_of_dominated (bound := fun _ => C) ?_ ?_ hConst ?_
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun y hy => by
        rw [← hMu]
        exact (hDslice y hy).aestronglyMeasurable_of_isCompact hK hKm
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun y hy =>
        hSupport.mono fun a ha => hDbound a ha y hy
    · apply hSupport.mono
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
  exact ⟨hOn.contDiffAt (ball_mem_nhds o hR),
    mem_of_superset (ball_mem_nhds o hR) fun x hx => hAverage x hx⟩

theorem contDiffAt_compact_general_average_of_joint
    {F : P × X → E} {o : P}
    (hK : IsCompact K) (hKm : MeasurableSet K) (hSupport : ∀ᵐ x ∂μ, x ∈ K)
    (hF : ∀ s ∈ K, ContDiffAt ℝ 1 F (o,s)) :
    ContDiffAt ℝ 1 (fun x => ∫ s, F (x,s) ∂μ) o ∧
      ∀ᶠ x in 𝓝 o, HasFDerivAt (fun y => ∫ s, F (y,s) ∂μ)
        (∫ s, (fderiv ℝ F (x,s)).comp (ContinuousLinearMap.inl ℝ P X) ∂μ) x := by
  let N : Set (P × X) := {p | ContDiffAt ℝ 1 F p}
  have hN : IsOpen N := isOpen_iff_mem_nhds.mpr fun p hp => by
    change ContDiffAt ℝ 1 F p at hp
    exact hp.eventually (by norm_num)
  obtain ⟨u,v,hu,hv,hou,hiv,hSub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := o)) hK hN
      (fun p hp => by
        obtain ⟨x,a⟩ := p
        obtain ⟨hx,ha⟩ := hp
        have he : x = o := Set.mem_singleton_iff.mp hx
        subst x
        exact hF a ha)
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hou (mem_singleton o)))
  let part : P →L[ℝ] P × X := ContinuousLinearMap.inl ℝ P X
  let F' (p : P × X) := (fderiv ℝ F p).comp part
  have hC (p : P × X) (hp : p ∈ closedBall o (R/2) ×ˢ K) :
      ContDiffAt ℝ 1 F p :=
    hSub ⟨hBall (closedBall_subset_ball (half_lt_self hR) hp.1), hiv hp.2⟩
  have hFcont : ContinuousOn F (closedBall o (R/2) ×ˢ K) :=
    fun p hp => (hC p hp).continuousAt.continuousWithinAt
  have hDcont : ContinuousOn F' (closedBall o (R/2) ×ˢ K) := by
    intro p hp
    exact (((ContinuousLinearMap.compL ℝ P (P × X) E).flip part).continuous.continuousAt.comp
      ((hC p hp).continuousAt_fderiv (by norm_num))).continuousWithinAt
  have hDeriv (x : P) (hx : x ∈ ball o (R/2)) (a : X) (ha : a ∈ K) :
      HasFDerivAt (fun y => F (y,a)) (F' (x,a)) x := by
    have hIn : HasFDerivAt (fun y : P => (y,a)) part x := by
      convert (part.hasFDerivAt (x := x)).add_const ((0,a) : P × X) using 1
      ext <;> simp [part]
    exact ((hC (x,a) ⟨ball_subset_closedBall hx,ha⟩).differentiableAt
      (by norm_num)).hasFDerivAt.comp x hIn
  have hAvg := contDiffAt_compact_general_average (half_pos hR) hK hKm hSupport hFcont hDcont hDeriv
  exact hAvg

theorem contDiffAt_two_compact_average_of_joint
    {F : P × X → E} {o : P}
    (hK : IsCompact K) (hKm : MeasurableSet K) (hSupport : ∀ᵐ x ∂μ, x ∈ K)
    (hF : ∀ s ∈ K, ContDiffAt ℝ 2 F (o,s)) :
    ContDiffAt ℝ 2 (fun x => ∫ s, F (x,s) ∂μ) o := by
  let part : P →L[ℝ] P × X := ContinuousLinearMap.inl ℝ P X
  let D (p : P × X) := (fderiv ℝ F p).comp part
  have hD (s : X) (hs : s ∈ K) : ContDiffAt ℝ 1 D (o,s) := by
    have h := (hF s hs).fderiv_right (m := 1) (by norm_num)
    exact (((ContinuousLinearMap.compL ℝ P (P × X) E).flip part).contDiff.contDiffAt.comp (o,s) h)
  have hDeriv := (contDiffAt_compact_general_average_of_joint hK hKm hSupport
    (fun s hs => (hF s hs).of_le (by norm_num))).2
  have hSmooth := (contDiffAt_compact_general_average_of_joint hK hKm hSupport hD).1
  change ContDiffAt ℝ ((1:ℕ)+1) _ o
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun x => ∫ s, D (x,s) ∂μ, ?_, hSmooth⟩
  exact ⟨_, hDeriv, fun _ h => h⟩

theorem contDiffAt_two_compact_signed_integral
    {F : P × X → ℝ} {o : P} (A : Set X) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (hK : IsCompact K) (hKm : MeasurableSet K) (hSupport : ∀ᵐ x ∂μ, x ∈ K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F (o,x)) :
    ContDiffAt ℝ 2 (fun p => ∫ x, (if x ∈ A then 1 else -1)*F (p,x) ∂μ) o := by
  classical
  have hL := contDiffAt_two_compact_average_of_joint (μ := μ.restrict A) hK hKm
    (ae_mono Measure.restrict_le_self hSupport) hF
  have hR := contDiffAt_two_compact_average_of_joint (μ := μ.restrict Aᶜ) hK hKm
    (ae_mono Measure.restrict_le_self hSupport) hF
  have hIntegrable : ∀ᶠ p in 𝓝 o, Integrable (fun x => F (p,x)) μ := by
    have hNear : ∀ᶠ p in 𝓝 o, ∀ x ∈ K, ContDiffAt ℝ 2 F (p,x) :=
      hK.eventually_forall_of_forall_eventually fun x hx => (hF x hx).eventually (by norm_num)
    filter_upwards [hNear] with p hp
    rw [← Measure.restrict_eq_self_of_ae_mem hSupport]
    have hContinuous : ContinuousOn (fun x => F (p,x)) K := by
      intro x hx
      have hcont := (hp x hx).continuousAt
      exact (hcont.comp_of_eq (by fun_prop : ContinuousAt (fun y => (p,y)) x) rfl).continuousWithinAt
    exact hContinuous.integrableOn_compact hK
  apply (hL.sub hR).congr_of_eventuallyEq
  filter_upwards [hIntegrable] with p hp
  change (∫ x, (if x ∈ A then 1 else -1)*F (p,x) ∂μ) =
    (∫ x in A, F (p,x) ∂μ) - (∫ x in Aᶜ, F (p,x) ∂μ)
  rw [← integral_indicator hA,← integral_indicator hA.compl,← integral_sub (hp.indicator hA)
    (hp.indicator hA.compl)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [hx]


theorem contDiffAt_two_interval_average_of_joint
    {F : P × ℝ → E} {o : P}
    (hF : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 F (o,s)) :
    ContDiffAt ℝ 2 (fun x => ∫ s in (0:ℝ)..1, F (x,s)) o := by
  have hAverage := contDiffAt_two_compact_average_of_joint
    (μ := volume.restrict (Icc (0:ℝ) 1)) isCompact_Icc measurableSet_Icc
    (ae_restrict_mem measurableSet_Icc) hF
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    using hAverage

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral
