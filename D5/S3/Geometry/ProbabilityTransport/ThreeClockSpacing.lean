/- GID: D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ThreeClockSpacing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing.claim; result=D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing.result; claim=D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing.claim
   digest: The three-clock address spacing is sharply attained at sorted duration ratio 2:4:13. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic.Linarith

/-! The maximum minimum address spacing for three clocks with four allowed rates. -/

set_option autoImplicit false
set_option linter.style.longLine false

public section

namespace D5.S3.Geometry.ProbabilityTransport.ThreeClockSpacing

private def difference : Fin 9 → ℤ := ![0, 2, -2, 5, -5, 7, -7, 12, -12]

private def Separated (a b c : ℝ) : Prop :=
  ∀ i j k : Fin 9, ¬ (i = 0 ∧ j = 0 ∧ k = 0) →
    2 ≤ |(difference i : ℝ) * a + (difference j : ℝ) * b + (difference k : ℝ) * c|

/-- A competitor reaches the threshold at different weights or exceeds it.
Weights are sorted and scaled to have sum 19. -/
def claim : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = 19 ∧
    Separated a b c ∧
      (¬ (a = 2 ∧ b = 4 ∧ c = 13) ∨
        ∀ i j k : Fin 9, ¬ (i = 0 ∧ j = 0 ∧ k = 0) →
          2 < |(difference i : ℝ) * a + (difference j : ℝ) * b + (difference k : ℝ) * c|)

-- Each internal node uses a genuine difference of two allowed state triples.
-- The resulting two real half-planes preserve every feasible duration.
set_option maxHeartbeats 2000000 in
private theorem unique_sorted (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hsum : a + b + c = 19) (hsep : Separated a b c) : a = 2 ∧ b = 4 ∧ c = 13 := by
  have side (i j k : Fin 9) (h : ¬ (i = 0 ∧ j = 0 ∧ k = 0)) :
      2 ≤ (difference i : ℝ) * a + (difference j : ℝ) * b + (difference k : ℝ) * c ∨
      -((difference i : ℝ) * a + (difference j : ℝ) * b + (difference k : ℝ) * c) ≥ 2 :=
    le_abs.mp (hsep i j k h)
  rcases side 3 2 0 (by decide) with h0 | h0 <;> norm_num [difference] at h0
  · rcases side 5 4 0 (by decide) with h1 | h1 <;> norm_num [difference] at h1
    · rcases side 1 2 0 (by decide) with h2 | h2 <;> norm_num [difference] at h2
      · exfalso
        linarith only [ha, hab, hbc, hsum, h0, h1, h2]
      · rcases side 7 6 2 (by decide) with h3 | h3 <;> norm_num [difference] at h3
        · rcases side 3 2 2 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · exfalso
            linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4]
          · rcases side 5 8 3 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 1 3 4 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
            · rcases side 3 1 4 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
        · rcases side 1 4 1 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · rcases side 3 0 2 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · exfalso
              linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5]
            · rcases side 7 4 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · rcases side 0 3 2 (by decide) with h7 | h7 <;> norm_num [difference] at h7
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
          · rcases side 7 8 1 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 3 6 1 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
            · rcases side 3 3 6 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · rcases side 3 1 4 (by decide) with h7 | h7 <;> norm_num [difference] at h7
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
    · rcases side 7 6 0 (by decide) with h2 | h2 <;> norm_num [difference] at h2
      · rcases side 3 0 2 (by decide) with h3 | h3 <;> norm_num [difference] at h3
        · rcases side 5 2 2 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · rcases side 0 1 2 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · exfalso
              linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5]
            · rcases side 5 6 1 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
          · rcases side 7 1 6 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 1 3 4 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
            · rcases side 3 5 6 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
        · rcases side 5 0 2 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · rcases side 1 4 1 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 3 5 4 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
            · rcases side 1 1 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
          · rcases side 7 2 2 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 0 3 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
            · rcases side 5 1 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · rcases side 0 5 2 (by decide) with h7 | h7 <;> norm_num [difference] at h7
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
                · rcases side 7 0 2 (by decide) with h8 | h8 <;> norm_num [difference] at h8
                  · exfalso
                    linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7, h8]
                  · exfalso
                    linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7, h8]
      · rcases side 1 1 2 (by decide) with h3 | h3 <;> norm_num [difference] at h3
        · rcases side 3 4 1 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · rcases side 3 0 2 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · exfalso
              linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5]
            · exfalso
              linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5]
          · rcases side 0 1 2 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · exfalso
              linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5]
            · rcases side 3 0 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
        · rcases side 3 6 1 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · rcases side 7 8 1 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 0 5 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · rcases side 1 3 2 (by decide) with h7 | h7 <;> norm_num [difference] at h7
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
                · refine ⟨?_, ?_, ?_⟩
                  all_goals linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
              · rcases side 1 5 2 (by decide) with h7 | h7 <;> norm_num [difference] at h7
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
                · rcases side 5 3 2 (by decide) with h8 | h8 <;> norm_num [difference] at h8
                  · exfalso
                    linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7, h8]
                  · exfalso
                    linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7, h8]
            · rcases side 0 3 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · rcases side 5 1 2 (by decide) with h7 | h7 <;> norm_num [difference] at h7
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
          · rcases side 5 0 2 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 5 3 4 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
            · rcases side 1 4 1 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · rcases side 5 6 1 (by decide) with h7 | h7 <;> norm_num [difference] at h7
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
  · rcases side 1 0 0 (by decide) with h1 | h1 <;> norm_num [difference] at h1
    · rcases side 3 1 2 (by decide) with h2 | h2 <;> norm_num [difference] at h2
      · rcases side 1 1 2 (by decide) with h3 | h3 <;> norm_num [difference] at h3
        · rcases side 0 1 2 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · exfalso
            linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4]
          · rcases side 1 3 4 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · exfalso
              linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5]
            · rcases side 5 0 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
        · rcases side 7 5 6 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · rcases side 5 3 4 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · exfalso
              linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5]
            · rcases side 1 5 4 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
          · rcases side 5 2 0 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 3 4 1 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
            · rcases side 7 0 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
      · rcases side 1 4 1 (by decide) with h3 | h3 <;> norm_num [difference] at h3
        · rcases side 5 2 0 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · exfalso
            linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4]
          · rcases side 1 3 2 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 0 3 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
            · rcases side 3 3 2 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
        · rcases side 5 1 2 (by decide) with h4 | h4 <;> norm_num [difference] at h4
          · exfalso
            linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4]
          · rcases side 3 4 1 (by decide) with h5 | h5 <;> norm_num [difference] at h5
            · rcases side 7 6 1 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
            · rcases side 7 2 0 (by decide) with h6 | h6 <;> norm_num [difference] at h6
              · rcases side 5 4 1 (by decide) with h7 | h7 <;> norm_num [difference] at h7
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
                · exfalso
                  linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6, h7]
              · exfalso
                linarith only [ha, hab, hbc, hsum, h0, h1, h2, h3, h4, h5, h6]
    · exfalso
      linarith only [ha, hab, hbc, hsum, h0, h1]

/-- Every competing sorted duration has spacing below the threshold, and
no sorted duration exceeds it. -/
theorem result : ¬ claim := by
  rintro ⟨a, b, c, ha, hab, hbc, hsum, hsep, hbad⟩
  obtain ⟨rfl, rfl, rfl⟩ := unique_sorted a b c ha hab hbc hsum hsep
  rcases hbad with hne | hstrict
  · exact hne ⟨rfl, rfl, rfl⟩
  · have h := hstrict 3 2 0 (by decide)
    norm_num [difference] at h

end D5.S3.Geometry.ProbabilityTransport.ThreeClockSpacing
