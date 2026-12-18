/- GID: D5/S3/Combinatorics/SquareTilings/LowerScheduleAsymptotics
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower schedule asymptotics for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerScheduleBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Develop lower schedule asymptotics for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology

namespace GKWSquareStage

theorem squareLog_atTop : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem square_eventually_log_pow_le (k : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, (Real.log (d : ℝ)) ^ k ≤ c * (d : ℝ) ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, squareLog_atTop.eventually_ge_atTop 0]
    with d hd hl
  simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hd

theorem squareMarkRate_eq_inv_pow (d : ℕ) :
    squareMarkRate d = ((Real.log (d : ℝ)) ^ 4)⁻¹ := by
  rw [squareMarkRate, inv_pow]

theorem squareMarkRate_le_half {d : ℕ} (hd : 2 ≤ Real.log (d : ℝ)) :
    squareMarkRate d ≤ 1 / 2 := by
  rw [squareMarkRate_eq_inv_pow]
  apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < Real.log (d : ℝ) ^ 4)).2
  have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hd 4
  norm_num at h ⊢
  linarith

theorem squareRounds_le_log_pow {d : ℕ} (hLog : 1 ≤ Real.log (d : ℝ)) :
    (squareRounds d : ℝ) ≤ 3 * (Real.log (d : ℝ)) ^ 5 := by
  let s := Real.log (d : ℝ)
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hLog
  have hP : 1 ≤ s^4 := one_le_pow₀ hLog
  have hLogS : Real.log s ≤ s := by
    linarith only [Real.log_le_sub_one_of_pos hs]
  have h := (squareRounds_time hLog).2
  rw [squareMarkRate_eq_inv_pow, inv_mul_eq_div] at h
  change (squareRounds d : ℝ) / s^4 ≤ 2 * Real.log s + (s^4)⁻¹ at h
  have hTime := (div_le_iff₀ (by positivity : 0 < s^4)).mp h
  rw [add_mul, inv_mul_cancel₀ (by positivity : s^4 ≠ 0)] at hTime
  have hFirst := mul_le_mul_of_nonneg_right hLogS (show 0 ≤ 2 * s^4 by positivity)
  have hSecond : 1 ≤ s^5 := one_le_pow₀ hLog
  change (squareRounds d : ℝ) ≤ 3 * s^5
  nlinarith only [hTime, hFirst, hSecond]

theorem squareSizeEnvelope_end_limit :
    Tendsto (fun d : ℕ => Real.exp (52 * squareMarkRate d ^ 2 * squareRounds d) - 1)
      atTop (𝓝 0) := by
  have hInv : Tendsto (fun d : ℕ => (Real.log (d : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp squareLog_atTop
  have hUpper : Tendsto (fun d : ℕ => 156 * ((Real.log (d : ℝ))⁻¹)^3) atTop (𝓝 0) := by
    simpa using (hInv.pow 3).const_mul (156 : ℝ)
  have hArg : Tendsto (fun d : ℕ => 52 * squareMarkRate d ^ 2 * squareRounds d)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.squeeze' hUpper
    · exact Eventually.of_forall fun d => by positivity
    · filter_upwards [squareLog_atTop.eventually_ge_atTop 1] with d hLog
      have hs : 0 < Real.log (d : ℝ) := lt_of_lt_of_le zero_lt_one hLog
      refine (mul_le_mul_of_nonneg_left (squareRounds_le_log_pow hLog) (by positivity)).trans_eq ?_
      rw [squareMarkRate]
      field_simp
      <;> ring
  simpa using (Real.continuous_exp.continuousAt.tendsto.comp hArg).sub_const 1

theorem squareStage_eventually_degree :
    ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧ 2 ≤ Real.log (d : ℝ) ∧
      ∀ i ≤ squareRounds d, 1 ≤ squareDegreeRef d i ∧
        0 < (squareStage d i).center ∧
        ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center ∧
        squareDegreeDeviation d ≤ (squareStage d i).center ∧
        ((squareStage d i).maxDegree : ℝ) ≤ (d : ℝ)^2 := by
  let C : ℝ := 102 * Real.exp 6 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_left (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ), squareLog_atTop.eventually_ge_atTop 2,
    square_eventually_log_pow_le 27 (show 0 < (1 / 5 : ℝ) by norm_num)
      (show 0 < Real.exp (-3) / (8 * C) by positivity)] with d hd hs hSmall
  refine ⟨hd, hs, ?_⟩
  intro i hi
  let s := Real.log (d : ℝ)
  let rate := squareMarkRate d
  let dev := squareDegreeDeviation d
  have hs₁ : 1 ≤ s := by dsimp [s]; linarith only [hs]
  have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one hs₁
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hr : 0 ≤ rate := by dsimp [rate, squareMarkRate]; positivity
  have hr₁ : rate ≤ 1 := (squareMarkRate_le_half hs).trans (by norm_num)
  have hDev : (d : ℝ) ≤ dev := by
    dsimp [dev, squareDegreeDeviation]
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hd₂]) (by norm_num)
  have hBudget : dev + 24 * rate * d + 8 ≤ 34 * dev := by
    have h := mul_le_mul_of_nonneg_right hr₁ hd₀
    nlinarith only [h, hDev, hd₂]
  have hExp₁ : Real.exp (6 * rate) ≤ Real.exp 6 := by
    apply Real.exp_le_exp.mpr
    linarith only [hr₁]
  have hExp₂ : Real.exp (-3) ≤ Real.exp (-3 * rate) := by
    apply Real.exp_le_exp.mpr
    linarith only [hr₁]
  have hGap := squareStage_gap_upper hs₁ hi
  have hRounds := squareRounds_le_log_pow (d := d) hs₁
  have hDevNonneg : 0 ≤ dev := hd₀.trans hDev
  have hBudgetNonneg : 0 ≤ dev + 24 * rate * d + 8 := by positivity
  have hS5 : 0 ≤ 3 * s^5 := mul_nonneg (by norm_num) (pow_nonneg hs₀.le _)
  have hLead : (squareRounds d : ℝ) * (dev + 24 * rate * d + 8) *
      (Real.exp (6 * rate) * s^12) ≤ 102 * Real.exp 6 * dev * s^17 := by
    calc
      _ ≤ (3 * s^5) * (34 * dev) * (Real.exp 6 * s^12) := by
        apply mul_le_mul (mul_le_mul hRounds hBudget hBudgetNonneg hS5)
        · exact mul_le_mul_of_nonneg_right hExp₁ (pow_nonneg hs₀.le _)
        · exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg hs₀.le _)
        · exact mul_nonneg hS5 (mul_nonneg (by norm_num) hDevNonneg)
      _ = _ := by ring
  have hDevOne : 1 ≤ dev := by linarith only [hd₂, hDev]
  have hPower : 1 ≤ s^17 := one_le_pow₀ hs₁
  have hLeadOne : 1 ≤ dev * s^17 := by
    simpa only [one_mul] using mul_le_mul hDevOne hPower zero_le_one (by dsimp [dev]; positivity)
  have hG : ((squareStage d i).gap : ℝ) ≤ C * dev * s^17 := by
    dsimp [C]
    nlinarith only [hGap, hLead, hLeadOne]
  have hMajor : C * dev * s^17 ≤ rate * (squareDegreeRef d i / 2) := by
    have hMul := mul_le_mul_of_nonneg_left hSmall
      (show 0 ≤ (8 * C) * dev by dsimp [dev]; positivity)
    have hPowers : (d : ℝ) ^ (1 / 5 : ℝ) * dev = (d : ℝ)^2 := by
      dsimp [dev, squareDegreeDeviation]
      rw [← Real.rpow_add (by linarith only [hd₂]), show (1 / 5 : ℝ) + 9 / 5 = (2 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hSimplify : (8 * C) * dev * (Real.exp (-3) / (8 * C) * (d : ℝ) ^ (1 / 5 : ℝ)) =
        Real.exp (-3) * (d : ℝ)^2 := by
      rw [← hPowers]
      field_simp
      <;> ring
    rw [hSimplify] at hMul
    have hLower := (squareStage_lower_refs hs₁ hi).2
    have hD : (d : ℝ)^2 / 4 ≤ (d.choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      nlinarith only [mul_nonneg hd₀ (show 0 ≤ (d : ℝ) - 2 by linarith only [hd₂])]
    have hNewLower : (d : ℝ)^2 / 4 * Real.exp (-3) / s^6 ≤ squareDegreeRef d i := by
      refine le_trans ?_ hLower
      gcongr
    have hR : rate = (s^4)⁻¹ := squareMarkRate_eq_inv_pow d
    rw [hR]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hNewLower (by norm_num)) (by positivity))
    have hRight : (s^4)⁻¹ * ((d : ℝ)^2 / 4 * Real.exp (-3) / s^6 / 2) =
        (Real.exp (-3) * (d : ℝ)^2) / (8 * s^10) := by
      field_simp
      <;> ring
    rw [hRight]
    apply (le_div_iff₀ (show 0 < 8 * s^10 by positivity)).2
    convert hMul using 1 <;> ring
  have hBoundOne : 1 ≤ C * dev * s^17 := by
    have h := mul_le_mul hC1 hLeadOne zero_le_one (by positivity : 0 ≤ C)
    simpa only [one_mul, mul_assoc] using h
  have hCenterRef : 1 ≤ squareDegreeRef d i / 2 := by
    have hRef : 0 ≤ squareDegreeRef d i := by unfold squareDegreeRef; positivity
    have hRefCap := mul_le_mul_of_nonneg_right hr₁ (show 0 ≤ squareDegreeRef d i / 2 by positivity)
    exact (hBoundOne.trans hMajor).trans (by simpa only [one_mul] using hRefCap)
  have hCenter : squareDegreeRef d i / 2 ≤ ((squareStage d i).center : ℝ) := by
    change squareDegreeRef d i / 2 ≤ (⌊squareDegreeRef d i⌋₊ : ℝ)
    have hFloor := Nat.lt_floor_add_one (squareDegreeRef d i)
    linarith only [hFloor, hCenterRef]
  have hRateCenter := hMajor.trans (mul_le_mul_of_nonneg_left hCenter hr)
  have hGap' := hG.trans hRateCenter
  have hCenterCap : ((squareStage d i).center : ℝ) ≤ (d.choose 2 : ℝ) := by
    have hRefNonneg : 0 ≤ squareDegreeRef d i := by unfold squareDegreeRef; positivity
    refine (Nat.floor_le hRefNonneg).trans ?_
    unfold squareDegreeRef
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff]
    calc
      _ = -(3 * rate * i) := by dsimp [rate]; ring
      _ ≤ 0 := neg_nonpos.mpr (by positivity)
  have hMax : ((squareStage d i).maxDegree : ℝ) ≤ (d : ℝ)^2 := by
    have hrCap := mul_le_mul_of_nonneg_right hr₁
      (Nat.cast_nonneg (α := ℝ) (squareStage d i).center)
    change (((squareStage d i).center + (squareStage d i).gap : ℕ) : ℝ) ≤ (d : ℝ)^2
    push_cast
    rw [Nat.cast_choose_two] at hCenterCap
    nlinarith only [hrCap, hGap', hCenterCap, hd₀]
  have hDevMajor : dev ≤ C * dev * s^17 := by
    calc
      dev = 1 * dev * 1 := by ring
      _ ≤ _ := by gcongr <;> first | assumption | positivity
  have hRateCenter' := mul_le_of_le_one_left
    (Nat.cast_nonneg (α := ℝ) (squareStage d i).center) hr₁
  exact ⟨by linarith only [hCenterRef], by exact_mod_cast (show (0 : ℝ) <
      (squareStage d i).center by linarith only [hCenterRef, hCenter]), hGap',
    hDevMajor.trans (hRateCenter.trans hRateCenter'), hMax⟩


end GKWSquareStage

end GKW
