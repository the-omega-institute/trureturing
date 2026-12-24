/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellPlusBlockMass
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellPlusBlockMass
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace and purity bounds control normalized plus-block mass after squaring. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pell plus-block mass

Trace weights and one-sided purity bounds give upper bounds for the
normalized plus-block mass after squaring and for its square.
-/

set_option warningAsError true

/-- The row 1 and row 2 trace weights and one-sided purity bounds control the
normalized plus-block mass after squaring, and its square. -/
theorem plusBlockMassAfterSquare_bounds {c z plusPurity minusPurity : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hz₁ : z ≤ 1)
    (hPlusPurity₀ : 0 ≤ plusPurity) (hPlusPurity₁ : plusPurity ≤ 1)
    (hMinusPurity : 1 / 2 ≤ minusPurity) :
    let plusSquareTrace := ((1 + c * z) / 2) ^ 2 * plusPurity
    let minusSquareTrace := ((1 - c * z) / 2) ^ 2 * minusPurity
    let mass := plusSquareTrace / (plusSquareTrace + minusSquareTrace)
    let bound := 2 * (1 + c * z) ^ 2 / (2 * (1 + c * z) ^ 2 + (1 - c * z) ^ 2)
    mass ≤ bound ∧ mass ^ 2 ≤ bound ^ 2 := by
  intro plusSquareTrace minusSquareTrace mass bound
  have hRetention : c * z < 1 := (mul_le_of_le_one_right hc₀ hz₁).trans_lt hc₁
  have hMinusWeight : 0 < 1 - c * z := sub_pos.mpr hRetention
  have hPlusTrace : 0 ≤ plusSquareTrace := mul_nonneg (sq_nonneg _) hPlusPurity₀
  have hMinusTrace : 0 < minusSquareTrace :=
    mul_pos (pow_pos (half_pos hMinusWeight) 2) (by linarith only [hMinusPurity])
  have hPlusUpper : 4 * plusSquareTrace ≤ (1 + c * z) ^ 2 := by
    calc
      _ = (1 + c * z) ^ 2 * plusPurity := by
        dsimp [plusSquareTrace]
        ring
      _ ≤ (1 + c * z) ^ 2 * 1 := mul_le_mul_of_nonneg_left hPlusPurity₁ (sq_nonneg _)
      _ = _ := mul_one _
  have hMinusLower : (1 - c * z) ^ 2 ≤ 8 * minusSquareTrace := by
    calc
      _ = 2 * (1 - c * z) ^ 2 * (1 / 2) := by ring
      _ ≤ 2 * (1 - c * z) ^ 2 * minusPurity :=
        mul_le_mul_of_nonneg_left hMinusPurity (mul_nonneg zero_le_two (sq_nonneg _))
      _ = _ := by
        dsimp [minusSquareTrace]
        ring
  have hCross : plusSquareTrace * (1 - c * z) ^ 2 ≤
      2 * (1 + c * z) ^ 2 * minusSquareTrace := by
    have hScaleMinus := mul_le_mul_of_nonneg_left hMinusLower hPlusTrace
    have hScalePlus := mul_le_mul_of_nonneg_right hPlusUpper hMinusTrace.le
    nlinarith only [hScaleMinus, hScalePlus]
  have hTraceSum : 0 < plusSquareTrace + minusSquareTrace :=
    add_pos_of_nonneg_of_pos hPlusTrace hMinusTrace
  have hBoundDenominator : 0 < 2 * (1 + c * z) ^ 2 + (1 - c * z) ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (sq_nonneg _)) (pow_pos hMinusWeight 2)
  have hMass : mass ≤ bound :=
    (div_le_div_iff₀ hTraceSum hBoundDenominator).2 (by nlinarith only [hCross])
  exact ⟨hMass, pow_le_pow_left₀ (div_nonneg hPlusTrace hTraceSum.le) hMass 2⟩
