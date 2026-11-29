/- GID: D5/S3/Analytic/GoldenTomography/FourClockCrossRatio
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/FourClockCrossRatio
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: The cross-ratio minimum across four bounded reading intervals excludes a one-pole fit. -/

import OmegaBuild.Commands
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

/-! # Robust four-clock obstruction to a scalar one-pole fit -/

namespace D5.S3.Analytic.GoldenTomography.FourClockCrossRatio

/-- This ordering gives a positive cross ratio for strictly monotone quadruples. -/
def crossRatio (u v w z : ℝ) : ℝ :=
  (u - v) / (u - w) * ((w - z) / (v - z))

private theorem adjacent_ratio_lower {u v w e u' v' w' : ℝ}
    (huv : 2 * e < u - v) (hvw : 2 * e < v - w) (he : 0 ≤ e)
    (hu : u - e ≤ u') (hv : v' ≤ v + e) (hw : w - e ≤ w')
    (hden : w' < u') :
    (u - v - 2 * e) / (u - w) ≤ (u' - v') / (u' - w') := by
  have hspan : 0 < u - w := by linarith
  apply (div_le_div_iff₀ hspan (sub_pos.mpr hden)).2
  nlinarith only [
    mul_nonneg (show 0 ≤ v - w + 2 * e by linarith) (sub_nonneg.mpr hu),
    mul_nonneg hspan.le (sub_nonneg.mpr hv),
    mul_nonneg (show 0 ≤ u - v - 2 * e by linarith) (sub_nonneg.mpr hw)]

/-- Symmetric reading intervals attain their minimum cross ratio at the alternating corner. -/
private theorem lower_cross_ratio {u v w z u' v' w' z' e : ℝ} (he : 0 ≤ e)
    (huv : 2 * e < u - v) (hvw : 2 * e < v - w) (hwz : 2 * e < w - z)
    (hu : |u' - u| ≤ e) (hv : |v' - v| ≤ e)
    (hw : |w' - w| ≤ e) (hz : |z' - z| ≤ e) :
    crossRatio (u - e) (v + e) (w - e) (z + e) ≤ crossRatio u' v' w' z' := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  have hleft := adjacent_ratio_lower huv hvw he
    (u' := u') (v' := v') (w' := w') (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hright := adjacent_ratio_lower
    (u := -z) (v := -w) (w := -v) (u' := -z') (v' := -w') (w' := -v')
    (by linarith) (by linarith) he (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hright' : (w - z - 2 * e) / (v - z) ≤ (w' - z') / (v' - z') := by
    have hnum : -z - -w - 2 * e = w - z - 2 * e := by ring
    have hden : -z - -v = v - z := by ring
    have hnum' : -z' - -w' = w' - z' := by ring
    have hden' : -z' - -v' = v' - z' := by ring
    simpa only [hnum, hden, hnum', hden'] using hright
  have hc : 0 ≤ (w - z - 2 * e) / (v - z) :=
    div_nonneg (by linarith) (by linarith)
  have hg : 0 ≤ (u' - v') / (u' - w') := div_nonneg (by linarith) (by linarith)
  have hcorner : crossRatio (u - e) (v + e) (w - e) (z + e) =
      (u - v - 2 * e) / (u - w) * ((w - z - 2 * e) / (v - z)) := by
    have hnum : u - e - (v + e) = u - v - 2 * e := by ring
    have hden : u - e - (w - e) = u - w := by ring
    have hnum' : w - e - (z + e) = w - z - 2 * e := by ring
    have hden' : v + e - (z + e) = v - z := by ring
    simp only [crossRatio, hnum, hden, hnum', hden']
  rw [hcorner]
  exact mul_le_mul hleft hright' hc hg

private theorem pole_sub (a r p x y : ℝ) (hx : p < x) (hy : p < y) :
    (a + r / (x - p)) - (a + r / (y - p)) =
      r * (y - x) / ((x - p) * (y - p)) := by
  field_simp [ne_of_gt (sub_pos.mpr hx), ne_of_gt (sub_pos.mpr hy)] <;> ring

/-- A positive one-pole Schur reading with an arbitrary visible offset preserves the cross ratio. -/
private theorem one_pole_cross_ratio {r p x₀ x₁ x₂ x₃ : ℝ} (a : ℝ) (hr : 0 < r)
    (hp : p < x₀) (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) :
    crossRatio (a + r / (x₀ - p)) (a + r / (x₁ - p))
      (a + r / (x₂ - p)) (a + r / (x₃ - p)) = crossRatio x₀ x₁ x₂ x₃ := by
  have hp₁ := hp.trans h₀₁
  have hp₂ := hp₁.trans h₁₂
  have hp₃ := hp₂.trans h₂₃
  have h₀₂ := h₀₁.trans h₁₂
  have h₁₃ := h₁₂.trans h₂₃
  unfold crossRatio
  rw [pole_sub a r p x₀ x₁ hp hp₁, pole_sub a r p x₀ x₂ hp hp₂,
    pole_sub a r p x₂ x₃ hp₂ hp₃, pole_sub a r p x₁ x₃ hp₁ hp₃]
  field_simp [hr.ne', (sub_pos.mpr hp).ne', (sub_pos.mpr hp₁).ne',
    (sub_pos.mpr hp₂).ne', (sub_pos.mpr hp₃).ne', (sub_pos.mpr h₀₂).ne',
    (sub_pos.mpr h₁₃).ne', (sub_neg.mpr h₀₂).ne, (sub_neg.mpr h₁₃).ne] <;> ring

/-- A corner cross ratio above the clock value excludes all exterior positive one-pole fits. -/
theorem no_one_pole_of_clock_cross_ratio_lt {u v w z x₀ x₁ x₂ x₃ e : ℝ}
    (he : 0 ≤ e) (huv : 2 * e < u - v) (hvw : 2 * e < v - w) (hwz : 2 * e < w - z)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃)
    (hgap : crossRatio x₀ x₁ x₂ x₃ < crossRatio (u - e) (v + e) (w - e) (z + e)) :
    ¬ ∃ a r p : ℝ, 0 < r ∧ p < x₀ ∧
      |a + r / (x₀ - p) - u| ≤ e ∧ |a + r / (x₁ - p) - v| ≤ e ∧
      |a + r / (x₂ - p) - w| ≤ e ∧ |a + r / (x₃ - p) - z| ≤ e := by
  rintro ⟨a, r, p, hr, hp, hu, hv, hw, hz⟩
  have bound := lower_cross_ratio he huv hvw hwz hu hv hw hz
  rw [one_pole_cross_ratio a hr hp h₀₁ h₁₂ h₂₃] at bound
  exact (not_lt_of_ge bound) hgap

end D5.S3.Analytic.GoldenTomography.FourClockCrossRatio
