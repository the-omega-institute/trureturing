/- GID: D5/S3/Combinatorics/SquareTilings/LowerDegreeSchedule
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower degree schedule for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageSchedule
import D5.S3.Combinatorics.SquareTilings.ReferenceDegrees

/-! Develop lower degree schedule for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

theorem roundedDegree_bridge (q next : StageParameters) {x rate : ℝ}
    (hx : 1 ≤ x) (hRate : 0 ≤ rate) (hRate₁ : rate ≤ 1 / 2)
    (hCenter : q.center = ⌊x⌋₊) (hNext : next.center = ⌊x * Real.exp (-3 * rate)⌋₊)
    (hP : q.p = rate / (q.center : ℝ)) (hGap : q.gap ≤ q.center)
    (hBudget : (1 + 6 * rate) * q.gap + q.degreeDeviation + 24 * rate * q.codegree + 4 ≤ next.gap) :
    q.driftCap + |q.nextCenter - (next.center : ℝ)| ≤ next.gap := by
  have hRound := rounded_reference_step_error hx hRate hRate₁
  rw [← hCenter, ← hNext, ← hP] at hRound
  have hRound' : |q.nextCenter - (next.center : ℝ)| ≤ 4 := by
    apply hRound.trans
    nlinarith only [mul_nonneg hRate (sub_nonneg.mpr hRate₁), hRate₁]
  have hCenterPos : 0 < (q.center : ℝ) := by
    rw [hCenter]
    exact_mod_cast Nat.floor_pos.mpr hx
  have hPNonneg : 0 ≤ q.p := hP ▸ div_nonneg hRate hCenterPos.le
  have hMax : (q.maxDegree : ℝ) ≤ 2 * q.center := by
    unfold StageParameters.maxDegree
    push_cast
    linarith only [show (q.gap : ℝ) ≤ q.center by exact_mod_cast hGap]
  have hMul : (q.maxDegree : ℝ) * q.p ≤ 2 * rate := by
    calc
      _ ≤ (2 * q.center) * q.p := mul_le_mul_of_nonneg_right hMax hPNonneg
      _ = _ := by rw [hP]; field_simp [hCenterPos.ne']
  have hFactor : 0 ≤ 3 * (q.gap : ℝ) + 12 * q.codegree := by positivity
  have hDrift := mul_le_mul_of_nonneg_right hMul hFactor
  unfold StageParameters.driftCap
  linarith only [hRound', hDrift, hBudget,
    show (q.maxDegree : ℝ) * (q.p * (3 * q.gap + 12 * q.codegree)) =
      ((q.maxDegree : ℝ) * q.p) * (3 * q.gap + 12 * q.codegree) by ring,
    show (1 + 6 * rate) * q.gap + q.degreeDeviation + 24 * rate * q.codegree + 4 =
      q.degreeDeviation + q.gap + (2 * rate) * (3 * q.gap + 12 * q.codegree) + 4 by ring]

noncomputable def degreeGapEnvelope (rate budget : ℝ) (i : ℕ) : ℕ :=
  ⌈(i : ℝ) * budget * Real.exp (6 * rate * i)⌉₊

theorem degreeGapEnvelope_step {rate budget forcing : ℝ}
    (hRate : 0 ≤ rate) (hRate₁ : rate ≤ 1 / 2) (hBudget : 0 ≤ budget)
    (hForcing : forcing + 4 ≤ budget) (i : ℕ) :
    (1 + 6 * rate) * (degreeGapEnvelope rate budget i : ℝ) + forcing ≤
      degreeGapEnvelope rate budget (i + 1) := by
  let a : ℝ := (i : ℝ) * budget * Real.exp (6 * rate * i)
  let b : ℝ := ((i : ℝ) + 1) * budget * Real.exp (6 * rate * ((i : ℝ) + 1))
  have hCoeff : 0 ≤ 1 + 6 * rate := by positivity
  have hCoeff₄ : 1 + 6 * rate ≤ 4 := by linarith
  have hExp : (1 + 6 * rate) * Real.exp (6 * rate * i) ≤
      Real.exp (6 * rate * ((i : ℝ) + 1)) := by
    rw [mul_add, mul_one, Real.exp_add, mul_comm (Real.exp (6 * rate * ↑i))]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans_eq'
      (add_comm _ _)) (Real.exp_nonneg _)
  have hOne : 1 ≤ Real.exp (6 * rate * ((i : ℝ) + 1)) := Real.one_le_exp (by positivity)
  have hA : (1 + 6 * rate) * a ≤ (i : ℝ) * budget * Real.exp (6 * rate * ((i : ℝ) + 1)) := by
    dsimp [a]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hExp (by positivity)
  have hB : (1 + 6 * rate) * a + budget ≤ b := by
    have hExtra := mul_le_mul_of_nonneg_left hOne hBudget
    rw [mul_one] at hExtra
    calc
      _ ≤ (i : ℝ) * budget * Real.exp (6 * rate * ((i : ℝ) + 1)) +
          budget * Real.exp (6 * rate * ((i : ℝ) + 1)) := add_le_add hA hExtra
      _ = b := by dsimp [b]; ring
  have hCeil : (⌈a⌉₊ : ℝ) ≤ a + 1 := (Nat.ceil_lt_add_one (by dsimp [a]; positivity)).le
  have hCeilB : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil _
  change (1 + 6 * rate) * (⌈a⌉₊ : ℝ) + forcing ≤ _
  rw [degreeGapEnvelope, Nat.cast_add, Nat.cast_one]
  change _ ≤ (⌈b⌉₊ : ℝ)
  have h := mul_le_mul_of_nonneg_left hCeil hCoeff
  linarith only [h, hCoeff₄, hForcing, hB, hCeilB]

end GKWSquareStage

end GKW
