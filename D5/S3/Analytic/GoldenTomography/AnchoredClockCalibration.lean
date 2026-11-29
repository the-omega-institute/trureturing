/- GID: D5/S3/Analytic/GoldenTomography/AnchoredClockCalibration
   generality: I
   mirror-B: D5/B/S3/Analytic/GoldenTomography/AnchoredClockCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/GoldenTomography/AnchoredClockCalibration.claim; result=D5/S3/Analytic/GoldenTomography/AnchoredClockCalibration.anchored_clock_calibration_obstruction; claim=D5/S3/Analytic/GoldenTomography/AnchoredClockCalibration.claim
   digest: An anchored exterior-clock calibration can hide a split positive pole at fixed residue mass. -/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Calibration with one anchored exterior clock

The refutation addresses the fixed-mass scalar question posed in issue #36019.
The witness matches a one-pole and a two-pole positive response at every
nominal exterior clock by changing the calibration of the one-pole model.
The actual frequency one is shared, and the responses differ when the
actual frequency two is shared. The norm margins use the triangle bound
on the full block and total residue 1/16.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.GoldenTomography.AnchoredClockCalibration

/-- A two-pole response with nodes ±h has a one-pole representation at a strictly
increasing reparametrization of the exterior clocks. The anchor at one and
the total residue are shared. The inequalities bound the clock error and
give the margins in the norm estimate with a coupling of norm one quarter. -/
private theorem calibration_witness
    (ε : ℚ) (hε : 0 < ε) :
    ∃ h : ℚ, 0 < h ∧ h + 1/4 < 1 ∧ h^2 + 1/4 < 1 ∧
      ∃ c : ℚ → ℚ, c 1 = 1 ∧
        (∀ ⦃x y : ℚ⦄, 1 ≤ x → x < y → c x < c y) ∧
        (∀ x : ℚ, 1 ≤ x →
          x ≤ c x ∧ c x - x < ε ∧
          (1/32)/(x-h) + (1/32)/(x+h) = (1/16)/(c x-h^2)) ∧
        (1/32)/(2-h) + (1/32)/(2+h) < (1/16)/(2-h^2) := by
  let h : ℚ := min (1/2) ε
  have hh : 0 < h := lt_min (by norm_num) hε
  have hhCap : h ≤ 1/2 := min_le_left _ _
  have hhBudget : h ≤ ε := min_le_right _ _
  have hhSqPos : 0 < h^2 := by simpa only [pow_two] using mul_pos hh hh
  have hhSqLt : h^2 < h := by
    simpa only [pow_two, mul_one] using
      (mul_lt_mul_of_pos_left (show h < 1 by linarith) hh)
  let c (x : ℚ) : ℚ := x + h^2 - h^2 / x
  refine ⟨h, hh, by linarith, by linarith, c, by simp [c], ?_, ?_, ?_⟩
  · intro x y hx hxy
    have hRecip := div_le_div_of_nonneg_left hhSqPos.le (show 0 < x by linarith) hxy.le
    dsimp [c]
    linarith
  · intro x hx
    have hxPos : 0 < x := by linarith
    have hRecip : h^2 / x ≤ h^2 := (div_le_iff₀ hxPos).mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hhSqPos.le])
    have hRecipPos : 0 < h^2 / x := div_pos hhSqPos hxPos
    refine ⟨by dsimp [c]; linarith, by dsimp [c]; linarith, ?_⟩
    have hMinus : 0 < x - h := by linarith
    have hPlus : 0 < x + h := by linarith
    have hDenom : 0 < c x - h^2 := by dsimp [c]; linarith
    have hClear : (c x - h^2) * x = (x-h)*(x+h) := by
      dsimp [c]
      field_simp [ne_of_gt hxPos] <;> ring
    calc
      (1/32)/(x-h) + (1/32)/(x+h) = (1/16) * x / ((x-h)*(x+h)) := by
        field_simp [ne_of_gt hMinus, ne_of_gt hPlus] <;> ring
      _ = (1/16)/(c x-h^2) := by
        rw [← hClear]
        field_simp [ne_of_gt hxPos, ne_of_gt hDenom] <;> ring
  · have hMinus : 0 < 2 - h := by linarith
    have hPlus : 0 < 2 + h := by linarith
    have hDenom : 0 < 2 - h^2 := by linarith
    calc
      (1/32)/(2-h) + (1/32)/(2+h) = (1/8) / ((2-h)*(2+h)) := by
        field_simp [ne_of_gt hMinus, ne_of_gt hPlus] <;> ring
      _ < (1/16)/(2-h^2) := by
        apply (div_lt_div_iff₀ (mul_pos hMinus hPlus) hDenom).mpr
        nlinarith [hhSqPos]

/-- The proposed identifiability property says some positive uniform error
budget suffices for matching anchored readings to fix the response at true
frequency two. The models have zero offset, equal positive residue mass, and
diagonal and coupling bounds giving strict contractions. -/
def claim : Prop :=
  ∃ ε : ℚ, 0 < ε ∧
    ∀ (h : ℚ) (c : ℚ → ℚ),
      0 < h → h + 1/4 < 1 → h^2 + 1/4 < 1 →
      c 1 = 1 →
      (∀ ⦃x y : ℚ⦄, 1 ≤ x → x < y → c x < c y) →
      (∀ x : ℚ, 1 ≤ x →
        x ≤ c x ∧ c x - x < ε ∧
        (1/32)/(x-h) + (1/32)/(x+h) = (1/16)/(c x-h^2)) →
      (1/32)/(2-h) + (1/32)/(2+h) = (1/16)/(2-h^2)

/-- At any positive error budget the two models can match every nominal
exterior reading while disagreeing at a second calibrated frequency. -/
theorem anchored_clock_calibration_obstruction : ¬ claim := by
  rintro ⟨ε, hε, identify⟩
  obtain ⟨h, hh, hCap, hSqCap, c, anchor, monotone, matches, separate⟩ :=
    calibration_witness ε hε
  exact separate.ne (identify h c hh hCap hSqCap anchor monotone matches)

end D5.S3.Analytic.GoldenTomography.AnchoredClockCalibration
