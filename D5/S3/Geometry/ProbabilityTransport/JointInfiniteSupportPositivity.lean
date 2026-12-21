/- GID: D5/S3/Geometry/ProbabilityTransport/JointInfiniteSupportPositivity
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointInfiniteSupportPositivity
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: A finite measure with infinite support has no positive automatic positivity budget. -/

import D5.S3.Geometry.ProbabilityTransport.JointMomentLocalization
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! # Positivity under two moment constraints on infinite support -/

namespace CostTransport.JointInfiniteSupportPositivity

open MeasureTheory Set Filter Topology
open CostTransport.JointMomentLocalization
open scoped BigOperators Function

private theorem negative_of_small_ball (Q : Measure ℝ) [IsFiniteMeasure Q] (h : ℝ → ℝ)
    (hh : Integrable h Q) (hNonneg : ∀ᵐ w ∂Q, 0 ≤ h w)
    {x y z ρ r : ℝ} (hx : x ∈ Q.support) (hy : y ∈ Q.support) (hz : z ∈ Q.support)
    (hxy : x < y) (hyz : y < z) (hρ : 0 < ρ)
    (hR : 0 < r) (hRadius : r < min (y-x) (z-y))
    (hIntegral : (∫ w in Metric.ball y r, h w ∂Q) < ρ/4) :
    ∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      (∫ w, u w ∂Q) = 0 ∧ (∫ w, u w*w ∂Q) = 0 ∧
      (∫ w, |u w| ∂Q) ≤ ρ ∧ ¬ (∀ᵐ w ∂Q, 0 ≤ h w+u w) := by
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

/-- Infinite support rules out every positive budget for automatic nonnegativity
under the zero ordinary and first moment constraints. -/
theorem exists_negativity_of_infinite_support (Q : Measure ℝ) [IsFiniteMeasure Q] (h : ℝ → ℝ)
    (hh : Integrable h Q) (hNonneg : ∀ᵐ w ∂Q, 0 ≤ h w)
    (hInfinite : Q.support.Infinite) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      (∫ w, u w ∂Q) = 0 ∧ (∫ w, u w*w ∂Q) = 0 ∧
      (∫ w, |u w| ∂Q) ≤ ρ ∧ ¬ (∀ᵐ w ∂Q, 0 ≤ h w+u w) := by
  classical
  have hQuarter : 0 < ρ/4 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((∫ w, h w ∂Q) / (ρ/4))
  have hBudget : (∫ w, h w ∂Q) < n * (ρ/4) := (div_lt_iff₀ hQuarter).mp hn
  obtain ⟨S,hS,hCard⟩ := hInfinite.exists_subset_card_eq (n+2)
  have hNE : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hNE
  let b := S.max' hNE
  have ha : a ∈ S := Finset.min'_mem S hNE
  have hb : b ∈ S := Finset.max'_mem S hNE
  have hab : a ≠ b := by
    intro heq
    have hSub : S ⊆ {a} := by
      intro y hy
      have hl : a ≤ y := S.min'_le y hy
      have hr : y ≤ b := S.le_max' y hy
      exact Finset.mem_singleton.mpr (le_antisymm (heq ▸ hr) hl)
    have hm := Finset.card_le_card hSub
    simp at hm
    omega
  let T := (S.erase a).erase b
  have hT : T.card = n := by
    dsimp [T]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,hb⟩),
      Finset.card_erase_of_mem ha, hCard]
    omega
  have hTS : T ⊆ S := (Finset.erase_subset b _).trans (Finset.erase_subset a S)
  have hBetween (y : ℝ) (hy : y ∈ T) : a < y ∧ y < b := by
    have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    have hyb : y ≠ b := (Finset.mem_erase.mp hy).1
    exact ⟨lt_of_le_of_ne (S.min'_le y (hTS hy)) hya.symm,
      lt_of_le_of_ne (S.le_max' y (hTS hy)) hyb⟩
  have hSeparation : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0,
      ∀ y ∈ S, ∀ z ∈ S, y ≠ z → r+r < dist y z := by
    apply (eventually_all_finset S).mpr
    intro y _
    apply (eventually_all_finset S).mpr
    intro z _
    by_cases h : y = z
    · simp [h]
    · have hδ : 0 < dist y z / 2 := div_pos (dist_pos.mpr h) (by norm_num)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with r hr _
      linarith
  have hPos : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hSep⟩ := (hPos.and hSeparation).exists
  have hDisjoint : Set.Pairwise (T : Set ℝ) (Disjoint on fun y => Metric.ball y r) := by
    intro i hi j hj hij
    exact Metric.ball_disjoint_ball (hSep i (hTS hi) j (hTS hj) hij).le
  have hUpper : ∑ y ∈ T, (∫ w in Metric.ball y r, h w ∂Q) ≤ ∫ w, h w ∂Q := by
    rw [← integral_biUnion_finset T (fun _ _ => Metric.isOpen_ball.measurableSet)
      hDisjoint (fun _ _ => hh.integrableOn)]
    exact setIntegral_le_integral hh hNonneg
  obtain ⟨y,hy,hSmall⟩ : ∃ y ∈ T, (∫ w in Metric.ball y r, h w ∂Q) < ρ/4 := by
    by_contra! hLarge
    have hSum := Finset.sum_le_sum (f := fun (_ : ℝ) => ρ/4) hLarge
    rw [Finset.sum_const, nsmul_eq_mul, hT] at hSum
    linarith only [hSum,hUpper,hBudget]
  obtain ⟨hay,hyb⟩ := hBetween y hy
  have hRadA := hSep y (hTS hy) a ha hay.ne'
  have hRadB := hSep y (hTS hy) b hb hyb.ne
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hay)] at hRadA
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyb)] at hRadB
  exact negative_of_small_ball Q h hh hNonneg (hS ha) (hS (hTS hy)) (hS hb)
    hay hyb hρ hr (lt_min (by linarith) (by linarith)) hSmall

end CostTransport.JointInfiniteSupportPositivity
