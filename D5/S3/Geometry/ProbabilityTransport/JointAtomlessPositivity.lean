/- GID: D5/S3/Geometry/ProbabilityTransport/JointAtomlessPositivity
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointAtomlessPositivity
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: A null interior support point permits a positivity violation at every positive budget. -/

import D5.S3.Geometry.ProbabilityTransport.JointMomentLocalization
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith

/-! # Positivity violations near an interior support point of zero mass -/

namespace CostTransport.JointAtomlessPositivity

open MeasureTheory Set Filter Topology
open CostTransport.JointMomentLocalization

private theorem choose_middle_ball (Q : Measure ℝ) [IsFiniteMeasure Q] (h : ℝ → ℝ)
    (hh : Integrable h Q) {y ε δ : ℝ} (hy : Q {y} = 0) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ (∫ w in Metric.ball y r, h w ∂Q) < ε := by
  have hMass := tendsto_measure_biInter_gt (μ := Q) (s := Metric.ball y) (a := (0:ℝ))
    (fun r _ => Metric.isOpen_ball.measurableSet.nullMeasurableSet)
    (fun _ _ _ hle => Metric.ball_subset_ball hle)
    ⟨1, zero_lt_one, measure_ne_top Q _⟩
  rw [Metric.biInter_gt_ball, Metric.closedBall_zero, hy] at hMass
  have hIntegral := hh.tendsto_setIntegral_nhds_zero hMass
  have hSmall := hIntegral.eventually (gt_mem_nhds hε)
  have hRadius : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0, r < δ :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)
  have hPos : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrad, hcut⟩ := (hPos.and (hRadius.and hSmall)).exists
  exact ⟨r,hr,hrad,hcut⟩

/-- A null singleton strictly between two other support points allows a
two-moment perturbation that breaks almost-everywhere nonnegativity at every
positive absolute-integral budget. -/
theorem exists_negativity_of_null_middle (Q : Measure ℝ) [IsFiniteMeasure Q] (h : ℝ → ℝ)
    (hh : Integrable h Q) (hNonneg : ∀ᵐ w ∂Q, 0 ≤ h w)
    {x y z ρ : ℝ} (hx : x ∈ Q.support) (hy : y ∈ Q.support) (hz : z ∈ Q.support)
    (hxy : x < y) (hyz : y < z) (hNull : Q {y} = 0) (hρ : 0 < ρ) :
    ∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      (∫ w, u w ∂Q) = 0 ∧ (∫ w, u w*w ∂Q) = 0 ∧
      (∫ w, |u w| ∂Q) ≤ ρ ∧ ¬ (∀ᵐ w ∂Q, 0 ≤ h w+u w) := by
  obtain ⟨r,hR,hRadius,hIntegral⟩ := choose_middle_ball Q h hh hNull
    (show 0 < ρ/4 by positivity) (lt_min (sub_pos.mpr hxy) (sub_pos.mpr hyz))
  let F (w : ℝ) := -max 0 (1-dist w y/r)
  have hContinuous : Continuous F := by unfold F; fun_prop
  have hFZero (w : ℝ) (hw : w ∉ Metric.ball y r) : F w = 0 := by
    have hDist : r ≤ dist w y := le_of_not_gt hw
    have hDiv : 1 ≤ dist w y/r := (le_div_iff₀ hR).mpr (by simpa)
    dsimp [F]
    rw [max_eq_left (sub_nonpos.mpr hDiv), neg_zero]
  have hFx : F x = 0 := by
    apply hFZero
    simp only [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxy), not_lt]
    linarith [hRadius.trans_le (min_le_left _ _)]
  have hFz : F z = 0 := by
    apply hFZero
    simp only [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hyz), not_lt]
    exact (hRadius.trans_le (min_le_right _ _)).le
  have hFy : F y = -1 := by simp [F]
  have hDefect :
      2*(1/4)*(z-x) < |(z-y)*F x-(z-x)*F y+(y-x)*F z| := by
    rw [hFx,hFy,hFz]
    norm_num
    have hPositive := sub_pos.mpr (hxy.trans hyz)
    rw [abs_of_pos (by linarith : 0 < z-x)]
    linarith
  obtain ⟨u,hu,huw,huF,h0,h1,hCost,hLoss⟩ :=
    exists_two_moment_pairing_gt Q F hContinuous hx hy hz hxy hyz hρ hDefect
  refine ⟨u,hu,huw,h0,h1,hCost,fun hPos => ?_⟩
  have hI : Integrable ((Metric.ball y r).indicator h) Q := hh.indicator Metric.isOpen_ball.measurableSet
  have hPoint : (fun w => u w*F w) ≤ᵐ[Q] (Metric.ball y r).indicator h := by
    filter_upwards [hPos,hNonneg] with w hw hh0
    by_cases hIn : w ∈ Metric.ball y r
    · rw [Set.indicator_of_mem hIn]
      have hFn : F w ≤ 0 := neg_nonpos.mpr (le_max_left _ _)
      have hF1 : -F w ≤ 1 := by
        dsimp [F]
        rw [neg_neg]
        exact max_le zero_le_one (by linarith [div_nonneg (dist_nonneg (x := w) (y := y)) hR.le])
      calc
        _ ≤ (-h w)*F w := mul_le_mul_of_nonpos_right (by linarith) hFn
        _ = h w*(-F w) := by ring
        _ ≤ h w := mul_le_of_le_one_right hh0 hF1
    · simp [Set.indicator_of_notMem hIn, hFZero w hIn]
  have hUpper := integral_mono_ae huF hI hPoint
  rw [integral_indicator Metric.isOpen_ball.measurableSet] at hUpper
  linarith only [hLoss,hUpper,hIntegral]

end CostTransport.JointAtomlessPositivity
