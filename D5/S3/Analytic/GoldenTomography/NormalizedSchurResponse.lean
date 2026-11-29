import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace-normalized Schur readings at two visible ports

Two diagonal Schur responses share their normalized sweep and a calibrated
reading even though the second response has two extra poles.
-/

namespace D5.S3.Analytic.GoldenTomography.NormalizedSchurResponse

/-- The left port of the response with two poles. -/
noncomputable def baseLeft (x : ℝ) : ℝ := (1 / 16) / (x + 1 / 4)

/-- The right port of the response with two poles. -/
noncomputable def baseRight (x : ℝ) : ℝ := (1 / 16) / (x - 1 / 4)

/-- The left port of the response with four poles. -/
noncomputable def extendedLeft (x : ℝ) : ℝ :=
  (3 / 64) / (x + 1 / 2) + (1 / 96) / (x + 1 / 4) + (1 / 192) / (x - 1 / 2)

/-- The right port of the response with four poles. -/
noncomputable def extendedRight (x : ℝ) : ℝ :=
  (1 / 64) / (x + 1 / 2) + (1 / 32) / (x - 1 / 4) + (1 / 64) / (x - 1 / 2)

private noncomputable def scale (x : ℝ) : ℝ :=
  1 + (1 - x) / (8 * ((x + 1 / 2) * (x - 1 / 2)))

/-- Both diagonal entries divided by the trace agree above the poles.
The two diagonal entries agree absolutely at one, and the traces differ at two. -/
theorem normalized_schur_reading_obstruction :
    (∀ x : ℝ, 1 ≤ x →
      let reading := extendedLeft x / (extendedLeft x + extendedRight x)
      0 < baseLeft x + baseRight x ∧ 0 < extendedLeft x + extendedRight x ∧
      baseLeft x / (baseLeft x + baseRight x) = reading ∧
      baseRight x / (baseLeft x + baseRight x) =
        extendedRight x / (extendedLeft x + extendedRight x)) ∧
    (baseLeft 1 = extendedLeft 1 ∧ baseRight 1 = extendedRight 1) ∧
    (baseLeft 2 + baseRight 2 - (extendedLeft 2 + extendedRight 2) = 2 / 945) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    dsimp only
    have hLower : 0 < x + (1 / 2 : ℝ) := by linarith
    have hLeft : 0 < x + (1 / 4 : ℝ) := by linarith
    have hRight : 0 < x - (1 / 4 : ℝ) := by linarith
    have hUpper : 0 < x - (1 / 2 : ℝ) := by linarith
    have hBase : 0 < baseLeft x + baseRight x := by
      unfold baseLeft baseRight
      positivity
    have hExtended : 0 < extendedLeft x + extendedRight x := by
      unfold extendedLeft extendedRight
      positivity
    have eqLeft : extendedLeft x = scale x * baseLeft x := by
      unfold extendedLeft scale baseLeft
      field_simp [ne_of_gt hLower, ne_of_gt hLeft, ne_of_gt hUpper] <;> ring
    have eqRight : extendedRight x = scale x * baseRight x := by
      unfold extendedRight scale baseRight
      field_simp [ne_of_gt hLower, ne_of_gt hRight, ne_of_gt hUpper] <;> ring
    refine ⟨hBase, hExtended, ?_, ?_⟩
    · field_simp [ne_of_gt hBase, ne_of_gt hExtended]
      rw [eqLeft, eqRight]
      ring
    · field_simp [ne_of_gt hBase, ne_of_gt hExtended]
      rw [eqLeft, eqRight]
      ring
  · norm_num [baseLeft, baseRight, extendedLeft, extendedRight]

end D5.S3.Analytic.GoldenTomography.NormalizedSchurResponse
