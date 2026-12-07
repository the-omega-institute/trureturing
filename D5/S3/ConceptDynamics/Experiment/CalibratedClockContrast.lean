/- GID: D5/S3/ConceptDynamics/Experiment/CalibratedClockContrast
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/CalibratedClockContrast
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact two-readout contrast interval under common timing and calibration errors. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The contrast cancels the nominal clock slope, with an exact remaining scalar interval. -/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Experiment.CalibratedClockContrast

/-- Contrast of two readings with respect to their nominal common timing tangents. -/
def contrast (clock₀ clock₁ first second : ℝ) : ℝ :=
  clock₁ * first - clock₀ * second

private noncomputable def aligned (weight cap : ℝ) : ℝ :=
  if 0 ≤ weight then cap else -cap

private theorem abs_aligned (weight cap : ℝ) (hcap : 0 ≤ cap) :
    |aligned weight cap| = cap := by
  by_cases hw : 0 ≤ weight <;> simp [aligned, hw, abs_of_nonneg hcap]

private theorem mul_aligned (weight cap : ℝ) :
    weight * aligned weight cap = |weight| * cap := by
  by_cases hw : 0 ≤ weight
  · simp [aligned, hw, abs_of_nonneg hw]
  · simp [aligned, hw, abs_of_nonpos (le_of_not_ge hw)]

/-- Exact attainable contrast values in the model of two calibrated clock tangents,
one shared clock offset and independent bounded additive residuals. -/
theorem contrast_interval_iff (clock₀ clock₁ signal₀ signal₁ phaseCap
    calibration₀ calibration₁ residual₀ residual₁ value : ℝ)
    (hphase : 0 ≤ phaseCap) (hc₀ : 0 ≤ calibration₀) (hc₁ : 0 ≤ calibration₁)
    (hr₀ : 0 ≤ residual₀) (hr₁ : 0 ≤ residual₁) :
    (∃ phase e₀ e₁ r₀ r₁ : ℝ,
      |phase| ≤ phaseCap ∧ |e₀| ≤ calibration₀ ∧ |e₁| ≤ calibration₁ ∧
      |r₀| ≤ residual₀ ∧ |r₁| ≤ residual₁ ∧
      value = contrast clock₀ clock₁ (signal₀ + phase * (clock₀ + e₀) + r₀)
        (signal₁ + phase * (clock₁ + e₁) + r₁)) ↔
    |value - contrast clock₀ clock₁ signal₀ signal₁| ≤
      phaseCap * (|clock₁| * calibration₀ + |clock₀| * calibration₁) +
      |clock₁| * residual₀ + |clock₀| * residual₁ := by
  let center := contrast clock₀ clock₁ signal₀ signal₁
  let budget := phaseCap * (|clock₁| * calibration₀ + |clock₀| * calibration₁) +
    |clock₁| * residual₀ + |clock₀| * residual₁
  have budget_nonneg : 0 ≤ budget := by
    dsimp [budget]
    positivity
  change _ ↔ |value - center| ≤ budget
  have expansion (phase e₀ e₁ r₀ r₁ : ℝ) :
      contrast clock₀ clock₁ (signal₀ + phase * (clock₀ + e₀) + r₀)
        (signal₁ + phase * (clock₁ + e₁) + r₁) - center =
        phase * (clock₁ * e₀ - clock₀ * e₁) + clock₁ * r₀ - clock₀ * r₁ := by
    unfold center contrast
    ring
  constructor
  · rintro ⟨phase, e₀, e₁, r₀, r₁, hp, he₀, he₁, h₀, h₁, rfl⟩
    rw [expansion]
    have calibration :
        |clock₁ * e₀ - clock₀ * e₁| ≤ |clock₁| * calibration₀ + |clock₀| * calibration₁ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left he₀ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left he₁ (abs_nonneg _))
    calc
      _ ≤ |phase * (clock₁ * e₀ - clock₀ * e₁) + clock₁ * r₀| + |clock₀ * r₁| :=
        abs_sub _ _
      _ ≤ (|phase * (clock₁ * e₀ - clock₀ * e₁)| + |clock₁ * r₀|) + |clock₀ * r₁| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ budget := by
        dsimp only [budget]
        simp only [abs_mul]
        have phase_bound := mul_le_mul hp calibration (abs_nonneg _) hphase
        exact add_le_add (add_le_add phase_bound (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
  · intro hvalue
    by_cases zero_budget : budget = 0
    · have hcenter : value = center := sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (hvalue.trans_eq zero_budget) (abs_nonneg _)))
      exact ⟨0, 0, 0, 0, 0, by simpa using hphase, by simpa using hc₀, by simpa using hc₁,
        by simpa using hr₀, by simpa using hr₁, by simpa [center] using hcenter⟩
    · have budget_pos : 0 < budget := lt_of_le_of_ne budget_nonneg (Ne.symm zero_budget)
      let scale := (value - center) / budget
      have hscale : |scale| ≤ 1 := by
        rw [show |scale| = |value - center| / budget by simp [scale, abs_div, abs_of_pos budget_pos]]
        exact (div_le_one budget_pos).2 hvalue
      have scale_eq : scale * budget = value - center := div_mul_cancel₀ _ zero_budget
      have scaled_cap (cap : ℝ) (hcap : 0 ≤ cap) : |scale * cap| ≤ cap := by
        simpa [abs_mul, abs_of_nonneg hcap] using mul_le_mul_of_nonneg_right hscale hcap
      refine ⟨scale * phaseCap, aligned clock₁ calibration₀, aligned (-clock₀) calibration₁,
        scale * aligned clock₁ residual₀, scale * aligned (-clock₀) residual₁, scaled_cap _ hphase,
        (abs_aligned _ _ hc₀).le, (abs_aligned _ _ hc₁).le, ?_, ?_, ?_⟩
      · rw [abs_mul, abs_aligned _ _ hr₀]
        simpa using mul_le_mul_of_nonneg_right hscale hr₀
      · rw [abs_mul, abs_aligned _ _ hr₁]
        simpa using mul_le_mul_of_nonneg_right hscale hr₁
      · apply (sub_left_inj (a := center)).mp
        rw [expansion, ← scale_eq]
        have hcal : clock₁ * aligned clock₁ calibration₀ - clock₀ * aligned (-clock₀) calibration₁ =
            |clock₁| * calibration₀ + |clock₀| * calibration₁ := by
          rw [sub_eq_add_neg, ← neg_mul, mul_aligned, mul_aligned, abs_neg]
        have hres : clock₁ * (scale * aligned clock₁ residual₀) -
            clock₀ * (scale * aligned (-clock₀) residual₁) =
            scale * (|clock₁| * residual₀ + |clock₀| * residual₁) := by
          calc
            _ = scale * (clock₁ * aligned clock₁ residual₀ + (-clock₀) * aligned (-clock₀) residual₁) := by
              ring
            _ = _ := by rw [mul_aligned, mul_aligned, abs_neg]
        rw [hcal, show scale * phaseCap *
              (|clock₁| * calibration₀ + |clock₀| * calibration₁) +
              clock₁ * (scale * aligned clock₁ residual₀) - clock₀ * (scale * aligned (-clock₀) residual₁) =
              scale * phaseCap * (|clock₁| * calibration₀ + |clock₀| * calibration₁) +
              (clock₁ * (scale * aligned clock₁ residual₀) - clock₀ * (scale * aligned (-clock₀) residual₁)) by ring,
            hres]
        dsimp [budget]
        ring

end D5.S3.ConceptDynamics.Experiment.CalibratedClockContrast
