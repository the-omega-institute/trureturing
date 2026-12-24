/- GID: D5/S3/Combinatorics/SquareTilings/SquareTilingLimit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SquareTilings/SquareTilingLimit
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: The normalized logarithm of the number of square tilings of the binary cube has the GKW limit. -/

import D5.S3.Combinatorics.SquareTilings.SquareDiscardCost

/-! The normalized logarithm of the number of square tilings of the binary cube has the GKW limit. -/

namespace GKW

open Filter Topology
open scoped BigOperators

namespace GKWSquareStage

noncomputable def squareConditioningCost (d : ℕ) : ℝ :=
  (squareRounds d : ℝ) * (2 * squareLocalError d + Real.log 2 / (2 : ℝ)^d)

noncomputable def squarePackingLowerBound (d : ℕ) : ℝ :=
  2 * (squarePackingPrice d / (2 : ℝ)^d) - Real.log (d : ℝ) -
    2 * squareConditioningCost d -
    2 * (Real.log (squareDiscardChoices d : ℝ) / (2 : ℝ)^d)

theorem squarePackingLowerBound_limit :
    Tendsto squarePackingLowerBound atTop (𝓝 (-(3 + Real.log 2) / 2)) := by
  change Tendsto (fun d => 2 * (squarePackingPrice d / (2 : ℝ)^d) - Real.log (d : ℝ) -
    2 * squareConditioningCost d - 2 * (Real.log (squareDiscardChoices d : ℝ) / (2 : ℝ)^d)) atTop _
  have hc : Tendsto squareConditioningCost atTop (𝓝 0) := squareConditioningCost_limit
  simpa using (squarePackingPrice_limit.sub (hc.const_mul (2 : ℝ))).sub
    (squareDiscardCost_limit.const_mul (2 : ℝ))

theorem squarePackings_eventually_log_lower :
    ∀ᶠ d : ℕ in atTop, 0 < (historyPackings d (squareHistories d)).ncard ∧
      squarePackingLowerBound d ≤
        Real.log (historyPackings d (squareHistories d)).ncard / gkwN d - Real.log (d : ℝ) := by
  filter_upwards [squarePackings_eventually_quantitative, squareLogGain_eventually_nonneg,
    eventually_ge_atTop (1 : ℕ)] with d hQuant hGain hd
  let N := (2 : ℝ)^d
  let F : ℝ := (historyPackings d (squareHistories d)).ncard
  let C : ℝ := squareDiscardChoices d
  have hN : 0 < N := by dsimp [N]; positivity
  have hHalf : 0 < gkwN d := by unfold gkwN; positivity
  have hC : 0 < C := Nat.cast_pos.mpr (squareDiscardChoices_pos d)
  have hM : 0 < squareStageMass d := by unfold squareStageMass; positivity
  have h := hQuant hGain
  change squareStageMass d ^ squareRounds d ≤ Real.exp (-squarePackingPrice d) * F * C at h
  have hF : 0 < F := by
    by_contra! hNeg
    exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_nonneg _) hNeg) hC.le).trans' h)) (pow_pos hM _)
  refine ⟨Nat.cast_pos.mp hF, ?_⟩
  have hLog := Real.log_le_log (pow_pos hM _) h
  rw [Real.log_pow, Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) hF.ne') hC.ne',
    Real.log_mul (Real.exp_ne_zero _) hF.ne', Real.log_exp] at hLog
  have hStageLog : Real.log (squareStageMass d) = -2 * squareLocalError d * N - Real.log 2 := by
    unfold squareStageMass
    rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp]
  rw [hStageLog] at hLog
  have hDenom : (1 : ℝ) / gkwN d = 2 / N := by
    change _ = 2 / (2 : ℝ)^d
    rw [squareN_double hd]
    field_simp
  have hScaled := mul_le_mul_of_nonneg_right hLog (show 0 ≤ 2 / N by positivity)
  have hK : ((squareRounds d : ℝ) * (-2 * squareLocalError d * N - Real.log 2)) *
      (2 / N) = -2 * squareConditioningCost d := by
    unfold squareConditioningCost
    change _ = -2 * ((squareRounds d : ℝ) * (2 * squareLocalError d + Real.log 2 / N))
    field_simp [hN.ne']
    <;> ring
  rw [hK] at hScaled
  change squarePackingLowerBound d ≤ Real.log F / gkwN d - Real.log (d : ℝ)
  unfold squarePackingLowerBound
  change 2 * (squarePackingPrice d / N) - Real.log (d : ℝ) -
    2 * squareConditioningCost d - 2 * (Real.log C / N) ≤ _
  rw [show Real.log F / gkwN d = Real.log F * (2 / N) by rw [div_eq_mul_one_div, hDenom]]
  simp only [div_eq_mul_inv] at hScaled ⊢
  nlinarith only [hScaled]

theorem gkw_square_tiling_constant :
    Tendsto (fun d : ℕ => Real.log (gkwF 2 d {2}) / gkwN d - Real.log d)
      atTop (𝓝 (-(3 + Real.log 2) / 2)) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply tendsto_order.2
  constructor
  · intro a ha
    let holes := fun d => gkwSmallHoleSets d (squareHoleBound d)
    let families := fun d => historyPackings d (squareHistories d)
    have hHoles := gkw_sparse_holes_limit squareHoleBound squareHoleBound_limit
    have hPenalty : Tendsto (fun d => (3 / 4 : ℝ) * (Real.log (holes d).card / gkwN d))
        atTop (𝓝 0) := by simpa [holes] using hHoles.const_mul (3 / 4 : ℝ)
    let lower := fun d => squarePackingLowerBound d -
      (3 / 4 : ℝ) * (Real.log (holes d).card / gkwN d) -
      (Real.log ((d : ℝ) + 2) - Real.log (d : ℝ))
    have hLower : Tendsto lower atTop (𝓝 (-(3 + Real.log 2) / 2)) := by
      simpa [lower] using (squarePackingLowerBound_limit.sub hPenalty).sub gkw_tendsto_log_two_step
    have hEventually := hLower.eventually (eventually_gt_nhds ha)
    filter_upwards [hEventually, squareLower_eventually_conditions, squarePackings_eventually_log_lower,
      eventually_ge_atTop (1 : ℕ)] with d hA cond hF hd
    have hHolePos : 0 < (holes d).card := by
      classical
      exact Finset.card_pos.mpr ⟨∅, by simp [holes, gkwSmallHoleSets]⟩
    have hCard := gkw_combined_four_layer_bound (holes d) (families d) (squarePackings_hole_sets cond)
    have hB := gkw_log_four_layer_bound (Nat.cast_pos.mpr hF.1) (Nat.cast_pos.mpr hHolePos) hCard
    have hScale : gkwN (d + 2) = 4 * gkwN d := by
      unfold gkwN
      rw [show d + 2 - 1 = (d - 1) + 2 by omega, pow_add]
      ring
    have hN : 0 < gkwN d := by unfold gkwN; positivity
    have hScaled := (div_le_div_iff_of_pos_right (by positivity : 0 < 4 * gkwN d)).2 hB
    have hScaled' : Real.log (families d).ncard / gkwN d -
        (3 / 4) * (Real.log (holes d).card / gkwN d) ≤
        Real.log (gkwF 2 (d + 2) {2}) / (4 * gkwN d) := by
      convert hScaled using 1
      field_simp [hN.ne']
      <;> ring
    change a < Real.log (gkwF 2 (d+2) {2}) / gkwN (d+2) - Real.log ((d+2 : ℕ) : ℝ)
    rw [hScale, Nat.cast_add]
    norm_num only [Nat.cast_ofNat]
    change a < squarePackingLowerBound d - (3 / 4) * (Real.log (holes d).card / gkwN d) -
      (Real.log ((d : ℝ) + 2) - Real.log (d : ℝ)) at hA
    have hLo : squarePackingLowerBound d ≤ Real.log (families d).ncard / gkwN d - Real.log (d : ℝ) := hF.2
    linarith only [hA, hLo, hScaled']
  · intro b hb
    exact (tendsto_add_atTop_nat 2).eventually (squareEntropy_eventually_lt b hb)


end GKWSquareStage

end GKW
