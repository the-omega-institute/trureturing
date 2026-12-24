/- GID: D5/S3/Combinatorics/SquareTilings/LowerParameters
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower parameters for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerStageTails

/-! Develop lower parameters for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

noncomputable def squareMarkRate (d : ℕ) : ℝ := (Real.log d)⁻¹ ^ 4

noncomputable def squareRounds (d : ℕ) : ℕ :=
  ⌈2 * Real.log (Real.log d) / squareMarkRate d⌉₊

noncomputable def squareVertexRef (d i : ℕ) : ℝ :=
  (2 : ℝ)^d * Real.exp (-squareMarkRate d * i)

noncomputable def squareDegreeRef (d i : ℕ) : ℝ :=
  (d.choose 2 : ℝ) * Real.exp (-3 * squareMarkRate d * i)

noncomputable def squareDegreeDeviation (d : ℕ) : ℝ := (d : ℝ) ^ (9 / 5 : ℝ)

noncomputable def squareStage (d i : ℕ) : StageParameters :=
  let rate := squareMarkRate d
  let center := ⌊squareDegreeRef d i⌋₊
  let deviation := squareDegreeDeviation d
  let countDeviation := rate^2 * squareVertexRef d i / 2
  { center := center
    gap := degreeGapEnvelope rate (deviation + 24 * rate * d + 8) i
    codegree := d
    p := rate / (center : ℝ)
    degreeDeviation := deviation
    markDeviation := countDeviation
    collisionDeviation := countDeviation }

theorem squareMarkRate_pos {d : ℕ} (hd : 1 < d) : 0 < squareMarkRate d := by
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
  unfold squareMarkRate
  positivity

theorem squareRounds_time {d : ℕ} (hLog : 1 ≤ Real.log (d : ℝ)) :
    2 * Real.log (Real.log d) ≤ squareMarkRate d * squareRounds d ∧
    squareMarkRate d * squareRounds d ≤ 2 * Real.log (Real.log d) + squareMarkRate d := by
  have hr : 0 < squareMarkRate d := by
    unfold squareMarkRate
    have : 0 < Real.log (d : ℝ) := by linarith
    positivity
  let target := 2 * Real.log (Real.log d)
  have hTarget : 0 ≤ target := mul_nonneg (by norm_num) (Real.log_nonneg hLog)
  have hLo := (div_le_iff₀ hr).mp (Nat.le_ceil (target / squareMarkRate d))
  have hHi := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg hTarget hr.le)).le hr.le
  rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne'] at hHi
  change target ≤ squareMarkRate d * (⌈target / squareMarkRate d⌉₊ : ℝ) ∧
    squareMarkRate d * (⌈target / squareMarkRate d⌉₊ : ℝ) ≤ target + squareMarkRate d
  rw [mul_comm (squareMarkRate d)]
  exact ⟨hLo, hHi⟩

theorem squareDegreeRef_succ (d i : ℕ) :
    squareDegreeRef d (i + 1) = squareDegreeRef d i * Real.exp (-3 * squareMarkRate d) := by
  unfold squareDegreeRef
  rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add]
  exact (mul_assoc _ _ _).symm

theorem squareVertexRef_succ (d i : ℕ) :
    squareVertexRef d (i + 1) = squareVertexRef d i * Real.exp (-squareMarkRate d) := by
  unfold squareVertexRef
  rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add]
  exact (mul_assoc _ _ _).symm

theorem squareStage_bridge (d i : ℕ) (hRate : squareMarkRate d ≤ 1 / 2)
    (hCenter : 1 ≤ squareDegreeRef d i)
    (hGap : (squareStage d i).gap ≤ (squareStage d i).center) :
    (squareStage d i).driftCap +
      |(squareStage d i).nextCenter - (squareStage d (i + 1)).center| ≤
      (squareStage d (i + 1)).gap := by
  have hRate₀ : 0 ≤ squareMarkRate d := by unfold squareMarkRate; positivity
  have hNext : (squareStage d (i + 1)).center =
      ⌊squareDegreeRef d i * Real.exp (-3 * squareMarkRate d)⌋₊ := by
    change ⌊squareDegreeRef d (i + 1)⌋₊ = _
    rw [squareDegreeRef_succ]
  apply roundedDegree_bridge _ _ hCenter hRate₀ hRate rfl hNext rfl hGap
  let forcing := squareDegreeDeviation d + 24 * squareMarkRate d * d + 4
  let budget := squareDegreeDeviation d + 24 * squareMarkRate d * d + 8
  have hBudget : 0 ≤ budget := by dsimp [budget, squareDegreeDeviation]; positivity
  have hForcing : forcing + 4 ≤ budget := by dsimp [forcing, budget]; linarith
  have h := degreeGapEnvelope_step hRate₀ hRate hBudget hForcing i
  change (1 + 6 * squareMarkRate d) *
      (degreeGapEnvelope (squareMarkRate d) budget i : ℝ) +
      squareDegreeDeviation d + 24 * squareMarkRate d * d + 4 ≤
      (degreeGapEnvelope (squareMarkRate d) budget (i + 1) : ℝ)
  dsimp [forcing] at h
  simpa only [← add_assoc] using h


end GKWSquareStage

end GKW
