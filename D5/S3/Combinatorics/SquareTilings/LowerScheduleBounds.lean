/- GID: D5/S3/Combinatorics/SquareTilings/LowerScheduleBounds
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower schedule bounds for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerScheduleMass

/-! Develop lower schedule bounds for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

theorem squareMarkRate_mul_log_pow (d : ℕ) (hLog : 0 < Real.log (d : ℝ)) :
    squareMarkRate d * (Real.log d)^4 = 1 := by
  rw [squareMarkRate, ← mul_pow, inv_mul_cancel₀ hLog.ne', one_pow]

theorem squareStage_lower_refs {d i : ℕ} (hLog : 1 ≤ Real.log (d : ℝ))
    (hi : i ≤ squareRounds d) :
    (2 : ℝ)^d * Real.exp (-squareMarkRate d) / (Real.log d)^2 ≤ squareVertexRef d i ∧
    (d.choose 2 : ℝ) * Real.exp (-3 * squareMarkRate d) / (Real.log d)^6 ≤
      squareDegreeRef d i := by
  have hLogPos : 0 < Real.log (d : ℝ) := by linarith only [hLog]
  let rate := squareMarkRate d
  let s := Real.log (d : ℝ)
  have hRate : 0 ≤ rate := by dsimp [rate, squareMarkRate]; positivity
  have hTime : rate * i ≤ 2 * Real.log s + rate := by
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hRate).trans (squareRounds_time hLog).2
  have hLogPow (k : ℕ) : Real.exp (-(k : ℝ) * Real.log s) = (s^k)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hLogPos]
  have hV : Real.exp (-rate) / s^2 ≤ Real.exp (-rate * i) := by
    rw [div_eq_mul_inv, ← hLogPow 2, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [hTime]
  have hD : Real.exp (-3 * rate) / s^6 ≤ Real.exp (-3 * rate * i) := by
    rw [div_eq_mul_inv, ← hLogPow 6, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [hTime]
  constructor
  · unfold squareVertexRef
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hV (by positivity)
  · unfold squareDegreeRef
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hD (by positivity)

theorem squareStage_gap_upper {d i : ℕ} (hLog : 1 ≤ Real.log (d : ℝ))
    (hi : i ≤ squareRounds d) :
    ((squareStage d i).gap : ℝ) ≤
      (squareRounds d : ℝ) * (squareDegreeDeviation d + 24 * squareMarkRate d * d + 8) *
        (Real.exp (6 * squareMarkRate d) * (Real.log d)^12) + 1 := by
  let rate := squareMarkRate d
  let s := Real.log (d : ℝ)
  let budget := squareDegreeDeviation d + 24 * rate * d + 8
  have hBudget : 0 ≤ budget := by dsimp [budget, rate, squareDegreeDeviation, squareMarkRate]; positivity
  have hRate : 0 ≤ rate := by dsimp [rate, squareMarkRate]; positivity
  have hS : 0 < s := by dsimp [s]; linarith only [hLog]
  have hTime : rate * i ≤ 2 * Real.log s + rate :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hRate).trans (squareRounds_time hLog).2
  have hExp : Real.exp (6 * rate * i) ≤ Real.exp (6 * rate) * s^12 := by
    rw [← Real.exp_log hS, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [hTime]
  change (⌈(i : ℝ) * budget * Real.exp (6 * rate * i)⌉₊ : ℝ) ≤ _
  have hCeil := (Nat.ceil_lt_add_one (show 0 ≤ (i : ℝ) * budget *
    Real.exp (6 * rate * i) by positivity)).le
  refine hCeil.trans (add_le_add_left ?_ 1)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hBudget)
    hExp (Real.exp_nonneg _) (by positivity)

theorem squareSizeEnvelope_le_atEnd {d i : ℕ} (hi : i ≤ squareRounds d) :
    vertexMassEnvelope (squareMarkRate d) i ≤
      Real.exp (52 * squareMarkRate d ^ 2 * squareRounds d) - 1 := by
  apply (vertexMassEnvelope_le_exp _ _).trans
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)


end GKWSquareStage

end GKW
