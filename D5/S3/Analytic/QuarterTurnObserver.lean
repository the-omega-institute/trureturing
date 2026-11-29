/- GID: D5/S3/Analytic/QuarterTurnObserver
   generality: G
   mirror-B: D5/B/S3/Analytic/QuarterTurnObserver
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: recover transverse probes from two quarter-turn contrasts -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.QuarterTurnObserver

/-- Positive quarter-turn reading minus the zero-azimuth reading. -/
def positiveContrast (c a b : ℝ) : ℝ := (c + b) - (c + a)

/-- Negative quarter-turn reading minus the same zero-azimuth reading. -/
def negativeContrast (c a b : ℝ) : ℝ := (c - b) - (c + a)

/-- The individual contrasts recover both doubled transverse coordinates. -/
theorem contrast_reconstruction (c a b : ℝ) :
    -(positiveContrast c a b + negativeContrast c a b) = 2*a ∧
      positiveContrast c a b - negativeContrast c a b = 2*b := by
  unfold positiveContrast negativeContrast
  constructor <;> ring

/-- Three equal raw readings characterize a probe with zero transverse part. -/
theorem three_readings_equal_iff (c a b : ℝ) :
    (c + b = c + a ∧ c - b = c + a) ↔ (a = 0 ∧ b = 0) := by
  constructor
  · rintro ⟨hp, hm⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    simp

/-- Squared contrast distance equals twice the squared transverse distance at any two offsets. -/
theorem contrast_distance_sq (c a b d u v : ℝ) :
    (positiveContrast c a b - positiveContrast d u v)^2 +
      (negativeContrast c a b - negativeContrast d u v)^2 = 2*((a-u)^2 + (b-v)^2) := by
  unfold positiveContrast negativeContrast
  ring

/-- A uniform error budget on the two contrasts gives the exact diamond in transverse coordinates. -/
theorem contrasts_within_iff (c a b ε : ℝ) :
    (|positiveContrast c a b| ≤ ε ∧ |negativeContrast c a b| ≤ ε) ↔ |a| + |b| ≤ ε := by
  simp only [positiveContrast, negativeContrast, abs_le, abs_eq_max_neg]
  grind

end D5.S3.Analytic.QuarterTurnObserver
