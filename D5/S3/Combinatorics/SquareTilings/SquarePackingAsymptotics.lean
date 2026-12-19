/- GID: D5/S3/Combinatorics/SquareTilings/SquarePackingAsymptotics
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop square packing asymptotics for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.SquarePackingLower
import D5.S3.Combinatorics.SquareTilings.SquareEntropyLimit

/-! Develop square packing asymptotics for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

namespace GKWSquareStage

noncomputable def squareRoundError (d : ℕ) : ℝ :=
  (squareRounds d : ℝ) * squareMarkRate d ^ 2

noncomputable def squareHoleFraction (d : ℕ) : ℝ :=
  (1 + squareEnvelopeEnd d) / (Real.log (d : ℝ))^2 + 16 * squareRoundError d

theorem squareInvLog_limit : Tendsto (fun d : ℕ => (Real.log (d : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp squareLog_atTop

theorem squareRoundError_bound {d : ℕ} (hLog : 1 ≤ Real.log (d : ℝ)) :
    squareRoundError d ≤ 3 * (Real.log (d : ℝ))⁻¹ ^ 3 := by
  let s := Real.log (d : ℝ)
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hLog
  have h := mul_le_mul_of_nonneg_right (squareRounds_le_log_pow hLog)
    (sq_nonneg (squareMarkRate d))
  refine h.trans_eq ?_
  rw [squareMarkRate]
  change 3 * s^5 * (s⁻¹ ^ 4)^2 = 3 * s⁻¹ ^ 3
  field_simp [hs.ne']
  <;> ring

theorem squareRoundError_limit : Tendsto squareRoundError atTop (𝓝 0) := by
  have hUpper : Tendsto (fun d : ℕ => 3 * (Real.log (d : ℝ))⁻¹ ^ 3) atTop (𝓝 0) := by
    simpa using (squareInvLog_limit.pow 3).const_mul (3 : ℝ)
  exact tendsto_const_nhds.squeeze' hUpper (Eventually.of_forall fun d => by
    unfold squareRoundError
    positivity) (squareLog_atTop.eventually_ge_atTop 1 |>.mono fun _ h => squareRoundError_bound h)

theorem squareRoundError_log_limit :
    Tendsto (fun d : ℕ => Real.log (d : ℝ) * squareRoundError d) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun d : ℕ => 3 * (Real.log (d : ℝ))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (squareInvLog_limit.pow 2).const_mul (3 : ℝ)
  apply tendsto_const_nhds.squeeze' hUpper
  · filter_upwards [squareLog_atTop.eventually_ge_atTop 1] with d hd
    have hs : 0 ≤ Real.log (d : ℝ) := zero_le_one.trans hd
    unfold squareRoundError
    positivity
  · filter_upwards [squareLog_atTop.eventually_ge_atTop 1] with d hd
    let s := Real.log (d : ℝ)
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one hd
    refine (mul_le_mul_of_nonneg_left (squareRoundError_bound hd) hs.le).trans_eq ?_
    change s * (3 * s⁻¹ ^ 3) = 3 * s⁻¹ ^ 2
    field_simp

theorem squareHoleFraction_limit : Tendsto squareHoleFraction atTop (𝓝 0) := by
  change Tendsto (fun d : ℕ => (1 + squareEnvelopeEnd d) / (Real.log (d : ℝ))^2 +
    16 * squareRoundError d) atTop (𝓝 0)
  have hE : Tendsto squareEnvelopeEnd atTop (𝓝 0) := squareSizeEnvelope_end_limit
  simpa only [inv_pow, div_eq_mul_inv, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_add] using ((hE.const_add (1 : ℝ)).mul (squareInvLog_limit.pow 2)).add
      (squareRoundError_limit.const_mul (16 : ℝ))

theorem squareHoleFraction_log_limit :
    Tendsto (fun d : ℕ => Real.log (d : ℝ) * squareHoleFraction d) atTop (𝓝 0) := by
  have hE : Tendsto squareEnvelopeEnd atTop (𝓝 0) := squareSizeEnvelope_end_limit
  have h := ((hE.const_add (1 : ℝ)).mul squareInvLog_limit).add
    (squareRoundError_log_limit.const_mul (16 : ℝ))
  simp only [add_zero, mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [squareLog_atTop.eventually_ge_atTop 1] with d hd
  have hs : 0 < Real.log (d : ℝ) := lt_of_lt_of_le zero_lt_one hd
  unfold squareHoleFraction
  field_simp
  <;> ring

theorem squareLogGain_centered_limit :
    Tendsto (fun d : ℕ => squareLogGain d / 2 - Real.log (d : ℝ))
      atTop (𝓝 ((1 - Real.log 2) / 2)) := by
  have hInv : Tendsto (fun d : ℕ => (1 : ℝ) / d) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := ((square_degree_log_limit.const_add (1 / 2 : ℝ)).sub squareMarkRate_limit).sub hInv
  convert h using 1
  · ext d
    unfold squareLogGain
    ring
  · ring_nf

theorem squareLogGain_eventually_nonneg : ∀ᶠ d : ℕ in atTop, 0 ≤ squareLogGain d := by
  let target := (1 - Real.log 2) / 2
  have h := squareLogGain_centered_limit.eventually
    (eventually_gt_nhds (show target - 1 < target by linarith))
  filter_upwards [h, squareLog_atTop.eventually_ge_atTop (1 - target)] with d hd hLog
  change target - 1 < squareLogGain d / 2 - Real.log (d : ℝ) at hd
  linarith only [hd, hLog]

theorem squareLogGain_mul_hole_limit :
    Tendsto (fun d : ℕ => squareLogGain d * squareHoleFraction d) atTop (𝓝 0) := by
  have h := (squareLogGain_centered_limit.mul squareHoleFraction_limit).add squareHoleFraction_log_limit
  have h' := h.const_mul (2 : ℝ)
  simp only [mul_zero, zero_add] at h'
  refine h'.congr' ?_
  exact Eventually.of_forall fun d => by ring

theorem squareHoleBudget_eq (d : ℕ) : squareHoleBudget d = (2 : ℝ)^d * squareHoleFraction d := by
  unfold squareHoleBudget squareHoleFraction squareRoundError squareDropBudget
  ring

theorem squareN_double {d : ℕ} (hd : 1 ≤ d) : (2 : ℝ)^d = 2 * gkwN d := by
  unfold gkwN
  nth_rw 1 [← Nat.sub_add_cancel hd]
  rw [pow_succ']

theorem squareInverseVertexCount_limit :
    Tendsto (fun d : ℕ => ((2 : ℝ)^d)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem squareHoleBound_limit :
    Tendsto (fun d : ℕ => (squareHoleBound d : ℝ) / gkwN d) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun d : ℕ => 2 * (squareHoleFraction d + ((2 : ℝ)^d)⁻¹)) atTop (𝓝 0) := by
    simpa using (squareHoleFraction_limit.add squareInverseVertexCount_limit).const_mul (2 : ℝ)
  apply tendsto_const_nhds.squeeze' hUpper
  · exact Eventually.of_forall fun d => by unfold gkwN; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ), squareLog_atTop.eventually_ge_atTop 1] with d hd hLog
    have hs : 0 < Real.log (d : ℝ) := lt_of_lt_of_le zero_lt_one hLog
    have hE := squareEnvelopeEnd_nonneg d
    have hFrac : 0 ≤ squareHoleFraction d := by unfold squareHoleFraction squareRoundError; positivity
    have hBudget : 0 ≤ squareHoleBudget d := by rw [squareHoleBudget_eq]; positivity
    have hCeil := (Nat.ceil_lt_add_one hBudget).le
    change (squareHoleBound d : ℝ) ≤ squareHoleBudget d + 1 at hCeil
    have hN : 0 < gkwN d := by unfold gkwN; positivity
    refine (div_le_div_of_nonneg_right hCeil hN.le).trans_eq ?_
    rw [squareHoleBudget_eq, squareN_double hd]
    field_simp
    <;> ring

theorem squarePackingPrice_limit :
    Tendsto (fun d : ℕ => 2 * (squarePackingPrice d / (2 : ℝ)^d) - Real.log (d : ℝ))
      atTop (𝓝 (-(3 + Real.log 2) / 2)) := by
  have hE : Tendsto squareEnvelopeEnd atTop (𝓝 0) := squareSizeEnvelope_end_limit
  have hM : Tendsto (fun d => squareMarkDensityUpper d * (1 + squareMarkRate d)^2)
      atTop (𝓝 1) := by
    have hM := ((hE.const_add (1 : ℝ)).mul (squareMarkRate_limit.const_add (1 : ℝ))).add
      (squareMarkRate_limit.const_mul (2 : ℝ))
    simpa [squareMarkDensityUpper] using hM.mul ((squareMarkRate_limit.const_add (1 : ℝ)).pow 2)
  have h := ((squareLogGain_centered_limit.sub (squareLogGain_mul_hole_limit.div_const 2)).sub
      (hM.const_mul (2 : ℝ))).sub squareRoundError_limit
  have hL : (1 - Real.log 2) / 2 - 0 / 2 - 2 * 1 - 0 = -(3 + Real.log 2) / 2 := by ring
  rw [hL] at h
  refine h.congr' (Eventually.of_forall fun d => ?_)
  dsimp only
  unfold squarePackingPrice
  rw [squareHoleBudget_eq]
  unfold squareRoundError squareMomentBudget squareMarkErrorBudget
  have hN : 0 < (2 : ℝ)^d := by positivity
  field_simp [hN.ne']
  <;> ring


end GKWSquareStage

end GKW
