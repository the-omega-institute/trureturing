/- GID: D5/S3/ConceptDynamics/Experiment/TwoFactorInteractionCalibration
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/TwoFactorInteractionCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The alternating measurement exactly determines the feasible gain set under cellwise error bounds and additive setting biases. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Experiment.TwoFactorInteractionCalibration

abbrev Cells := Bool → Bool → ℝ

/-- The raw two-factor contrast in cell order `(++,+−,−+,−−)`. -/
def alternating (value : Cells) : ℝ :=
  value true true - value true false - value false true + value false false

def errorBudget (bound : Cells) : ℝ :=
  bound true true + bound true false + bound false true + bound false false

private theorem offsets_of_zero (value : Cells) (h : alternating value = 0) :
    ∃ row col : Bool → ℝ, ∀ p r, value p r = row p + col r := by
  refine ⟨fun p => value p true, fun r => if r then 0 else value true false - value true true, ?_⟩
  intro p r
  unfold alternating at h
  cases p <;> cases r
  all_goals simp
  linarith

/-- The bounded-error test is exact even with arbitrary row and column offsets.
The template can model unequal gains or a failed orientation reversal. -/
theorem feasible_iff (measurement template bound : Cells) (gain : ℝ)
    (nonnegative : ∀ p r, 0 ≤ bound p r) :
    (∃ (row col : Bool → ℝ) (err : Cells),
      (∀ p r, measurement p r = row p + col r + gain * template p r + err p r) ∧
      ∀ p r, |err p r| ≤ bound p r) ↔
    |alternating measurement - gain * alternating template| ≤ errorBudget bound := by
  constructor
  · rintro ⟨row, col, err, hfit, hbound⟩
    have hcontrast : alternating measurement - gain * alternating template = alternating err := by
      unfold alternating
      rw [hfit true true, hfit true false, hfit false true, hfit false false]
      ring
    rw [hcontrast, abs_le]
    have hPP := abs_le.mp (hbound true true)
    have hPM := abs_le.mp (hbound true false)
    have hMP := abs_le.mp (hbound false true)
    have hMM := abs_le.mp (hbound false false)
    unfold alternating errorBudget
    exact ⟨by linarith [hPP.1, hPM.2, hMP.2, hMM.1],
      by linarith [hPP.2, hPM.1, hMP.1, hMM.2]⟩
  · intro h
    let defect := alternating measurement - gain * alternating template
    let budget := errorBudget bound
    have hb : 0 ≤ budget := by
      unfold budget errorBudget
      exact add_nonneg (add_nonneg (add_nonneg (nonnegative _ _) (nonnegative _ _))
        (nonnegative _ _)) (nonnegative _ _)
    change |defect| ≤ budget at h
    let scale := if budget = 0 then 0 else defect / budget
    have hscale : |scale| ≤ 1 := by
      by_cases hz : budget = 0
      · simp [scale, hz]
      · have hp : 0 < budget := lt_of_le_of_ne hb (Ne.symm hz)
        dsimp only [scale]
        rw [ite_eq_right hz, abs_div, abs_of_nonneg hb, div_le_iff₀ hp, one_mul]
        exact h
    have hprod : scale * budget = defect := by
      by_cases hz : budget = 0
      · have hd := abs_le.mp h
        simp [hz] at hd
        have : defect = 0 := le_antisymm hd.2 hd.1
        simp [hz, this]
      · dsimp only [scale]
        rw [ite_eq_right hz, div_mul_cancel₀ _ hz]
    let err : Cells := fun p r => (if p = r then scale else -scale) * bound p r
    have he (p r : Bool) : |err p r| ≤ bound p r := by
      unfold err
      rw [abs_mul, abs_of_nonneg (nonnegative p r)]
      have hf : |(if p = r then scale else -scale)| ≤ 1 := by
        split <;> simpa only [abs_neg] using hscale
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (nonnegative p r)
    have herr : alternating err = defect := by
      rw [← hprod]
      simp [err, alternating, budget, errorBudget]
      ring
    let remainder : Cells := fun p r => measurement p r - gain * template p r - err p r
    have hrem : alternating remainder = 0 := by
      calc
        alternating remainder =
            alternating measurement - gain * alternating template - alternating err := by
          unfold alternating remainder
          ring
        _ = 0 := by rw [herr]; exact sub_self _
    obtain ⟨row, col, hc⟩ := offsets_of_zero remainder hrem
    refine ⟨row, col, err, ?_, he⟩
    intro p r
    have hp := hc p r
    dsimp [remainder] at hp
    linarith

end D5.S3.ConceptDynamics.Experiment.TwoFactorInteractionCalibration
