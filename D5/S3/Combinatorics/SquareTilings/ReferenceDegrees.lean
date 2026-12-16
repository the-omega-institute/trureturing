/- GID: D5/S3/Combinatorics/SquareTilings/ReferenceDegrees
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop reference degrees for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.GeometricMoments

/-! Develop reference degrees for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology

namespace GKWSquareStage

theorem log_one_sub_interval {x : ℝ} (hx₁ : x < 1) :
    -x / (1 - x) ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have hPos : 0 < 1 - x := sub_pos.mpr hx₁
  have h₁ := Real.one_sub_inv_le_log_of_pos hPos
  have h₂ := Real.log_le_sub_one_of_pos hPos
  have hEq : 1 - (1 - x)⁻¹ = -x / (1 - x) := by field_simp [hPos.ne']; ring
  rw [hEq] at h₁
  exact ⟨h₁, by linarith only [h₂]⟩

theorem referenceStep_error {center : ℕ} {rate : ℝ}
    (hCenter : 0 < center) (hRate : 0 ≤ rate) (hRate₁ : rate ≤ 1/2) :
    |((center : ℝ) * (1 - rate / center) ^ (3 * center)) -
      (center : ℝ) * Real.exp (-3 * rate)| ≤ 6 * rate^2 := by
  let C : ℝ := center
  let p := rate / C
  have hC : 0 < C := by dsimp [C]; exact_mod_cast hCenter
  have hC₁ : 1 ≤ C := by dsimp [C]; exact_mod_cast (show 1 ≤ center by omega)
  have hp : 0 ≤ p := div_nonneg hRate hC.le
  have hp₁ : p ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hC₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (div_le_iff₀ hC).mpr (hRate₁.trans (by simpa [mul_comm] using h))
  have hDen : 0 < 1 - p := by linarith only [hp₁]
  have hDen₁ : 1/2 ≤ 1 - p := by linarith only [hp₁]
  have hMul : C * p = rate := by
    dsimp [p]
    exact mul_div_cancel₀ _ hC.ne'
  have ⟨hLogLo, hLogHi⟩ := log_one_sub_interval (x := p) (by linarith only [hp₁])
  let ε := -3 * rate - 3 * C * Real.log (1 - p)
  have hε : 0 ≤ ε := by
    have h := mul_le_mul_of_nonneg_left hLogHi (show 0 ≤ 3*C by positivity)
    dsimp [ε]
    nlinarith only [h, hMul]
  have hLo := mul_le_mul_of_nonneg_left hLogLo (show 0 ≤ 3*C by positivity)
  rw [← mul_div_assoc] at hLo
  have hFrac : -(3 * rate) / (1 - p) ≤ 3 * C * Real.log (1 - p) := by
    have hProd : 3*C * -p = -(3 * rate) := by linear_combination -3*hMul
    rw [← hProd]
    exact hLo
  have hεCap : ε ≤ 3 * rate * p / (1 - p) := by
    dsimp [ε]
    have hEq : -(3 * rate) / (1 - p) + 3 * rate =
      -(3 * rate * p / (1 - p)) := by field_simp [hDen.ne']; ring
    linarith only [hFrac, hEq]
  have hWeighted : C * ε ≤ 6 * rate^2 := by
    have h := mul_le_mul_of_nonneg_left hεCap hC.le
    rw [← mul_div_assoc] at h
    have hProd : C * (3 * rate * p) = 3 * rate^2 := by
      calc
        _ = (3*rate) * (C*p) := by ring
        _ = _ := by rw [hMul]; ring
    rw [hProd] at h
    apply h.trans
    apply (div_le_iff₀ hDen).mpr
    have h := mul_le_mul_of_nonneg_left hDen₁ (show 0 ≤ 6 * rate^2 by positivity)
    nlinarith only [h]
  have hExpForm : (1 - p) ^ (3 * center) =
      Real.exp (-3 * rate) * Real.exp (-ε) := by
    rw [← Real.exp_add]
    have hEq : -3 * rate + -ε = (3 * center : ℕ) * Real.log (1 - p) := by
      dsimp [ε, C]
      push_cast
      ring
    rw [hEq, Real.exp_nat_mul, Real.exp_log hDen]
  have hA : 0 ≤ 1 - Real.exp (-ε) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε))
  have hB : 1 - Real.exp (-ε) ≤ ε := by
    linarith only [Real.add_one_le_exp (-ε)]
  have hFactor : Real.exp (-3 * rate) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hRate])
  change |C * (1 - p) ^ (3 * center) - C * Real.exp (-3 * rate)| ≤ _
  rw [hExpForm]
  have hExpr : C * (Real.exp (-3 * rate) * Real.exp (-ε)) - C * Real.exp (-3 * rate) =
      -(C * (Real.exp (-3 * rate) * (1 - Real.exp (-ε)))) := by ring
  rw [hExpr, abs_neg, abs_of_nonneg (by positivity)]
  apply le_trans _ hWeighted
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact (mul_le_mul_of_nonneg_right hFactor hA).trans (by simpa using hB)

theorem rounded_reference_step_error {x rate : ℝ}
    (hx : 1 ≤ x) (hRate : 0 ≤ rate) (hRate₁ : rate ≤ 1 / 2) :
    |(⌊x⌋₊ : ℝ) * (1 - rate / (⌊x⌋₊ : ℝ)) ^ (3 * ⌊x⌋₊) -
      (⌊x * Real.exp (-3 * rate)⌋₊ : ℝ)| ≤ 6 * rate ^ 2 + 2 := by
  let decay := Real.exp (-3 * rate)
  have hDecay : 0 ≤ decay := Real.exp_nonneg _
  have hDecay₁ : decay ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hx₀ : 0 ≤ x := by linarith
  have hCenter : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hFirst := referenceStep_error hCenter hRate hRate₁
  have hFloor (y : ℝ) (hy : 0 ≤ y) : |(⌊y⌋₊ : ℝ) - y| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hy))]
    linarith [Nat.lt_floor_add_one y]
  have hMid : |(⌊x⌋₊ : ℝ) * decay - x * decay| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hDecay]
    calc
      _ ≤ 1 * decay := mul_le_mul_of_nonneg_right (hFloor x hx₀) hDecay
      _ ≤ _ := by simpa using hDecay₁
  have hLast : |x * decay - (⌊x * decay⌋₊ : ℝ)| ≤ 1 := by
    rw [abs_sub_comm]
    exact hFloor _ (mul_nonneg hx₀ hDecay)
  let actual := (⌊x⌋₊ : ℝ) * (1 - rate / (⌊x⌋₊ : ℝ)) ^ (3 * ⌊x⌋₊)
  calc
    _ ≤ |actual - (⌊x⌋₊ : ℝ) * decay| + |(⌊x⌋₊ : ℝ) * decay - (⌊x * decay⌋₊ : ℝ)| :=
      abs_sub_le _ _ _
    _ ≤ 6 * rate ^ 2 + (|(⌊x⌋₊ : ℝ) * decay - x * decay| +
          |x * decay - (⌊x * decay⌋₊ : ℝ)|) := add_le_add hFirst (abs_sub_le _ _ _)
    _ ≤ _ := by linarith only [hMid, hLast]

end GKWSquareStage

end GKW
