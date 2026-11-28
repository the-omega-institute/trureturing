/- GID: D5/S3/Quantum/AURICOmega/IntegerGramUnitFidelity
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/IntegerGramUnitFidelity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify the reading gaps compatible with bounded integer Gram weights. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

/-!
Bounded integer Gram tests at unit fidelity on three points.
-/

compile_only_with_mathlib

public section

namespace D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity

/-- For a symmetric unit-diagonal three-point kernel with first mutual reading one,
the last two readings are `a` and `b`. The quadratic form uses integer weights
`p,q,r` with each absolute value bounded by the positive integer `B`.
The compatible absolute reading gaps are precisely the closed interval
from zero to `1 / (2 * B)`. -/
theorem exists_integer_gram_gap_iff (B : ℤ) (hB : 0 < B) (d : ℚ) :
    (∃ a b : ℚ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ |a - b| = d ∧
      ∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
        0 ≤ ((p : ℚ) + (q : ℚ)) ^ 2 + (r : ℚ) ^ 2 +
          2 * (r : ℚ) * ((p : ℚ) * a + (q : ℚ) * b)) ↔
    0 ≤ d ∧ 2 * (B : ℚ) * d ≤ 1 := by
  have hB1 : (1 : ℤ) ≤ B := by omega
  constructor
  · rintro ⟨a, b, _, _, _, _, hgap, hprobe⟩
    have habs : |B| ≤ B := by simp [abs_of_pos hB]
    have hnegabs : |-B| ≤ B := by simpa only [abs_neg] using habs
    have hposOne : |(1 : ℤ)| ≤ B := by rw [abs_of_nonneg (by norm_num)]; exact hB1
    have hnegOne : |(-1 : ℤ)| ≤ B := by rw [abs_neg]; exact hposOne
    have hp := hprobe B (-B) 1 habs hnegabs hposOne
    have hm := hprobe B (-B) (-1) habs hnegabs hnegOne
    push_cast at hp hm
    refine ⟨hgap ▸ abs_nonneg _, ?_⟩
    rw [← hgap]
    rcases le_total 0 (a - b) with h | h
    · rw [abs_of_nonneg h]
      linarith only [hm]
    · rw [abs_of_nonpos h]
      linarith only [hp]
  · rintro ⟨hd, hBd⟩
    have hd1 : d ≤ 1 := by
      have hB1q : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB1
      nlinarith only [hB1q, hBd, hd, mul_nonneg (sub_nonneg.mpr hB1q) hd]
    refine ⟨d, 0, hd, hd1, le_rfl, zero_le_one, by simp [abs_of_nonneg hd], ?_⟩
    intro p q r hp _ _
    have hpq : |(p : ℚ)| ≤ (B : ℚ) := by exact_mod_cast hp
    have hpr : |2 * (r : ℚ) * ((p : ℚ) * d)| ≤ |(r : ℚ)| := by
      calc
        _ = (2 * |(p : ℚ)| * d) * |(r : ℚ)| := by
          simp only [abs_mul, abs_two, abs_of_nonneg hd]
          ring
        _ ≤ (2 * (B : ℚ) * d) * |(r : ℚ)| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpq (by norm_num)) hd) (abs_nonneg (r : ℚ))
        _ ≤ |(r : ℚ)| := by simpa using
          mul_le_mul_of_nonneg_right hBd (abs_nonneg (r : ℚ))
    have hrsq : |r| ≤ r ^ 2 := by
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · have h1 : 1 ≤ |r| := by
          have hpos := abs_pos.mpr hr
          omega
        calc
          |r| = 1 * |r| := by rw [one_mul]
          _ ≤ |r| * |r| := mul_le_mul_of_nonneg_right h1 (abs_nonneg r)
          _ = r ^ 2 := by rw [← abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg r)]
    have hrsqQ : |(r : ℚ)| ≤ (r : ℚ) ^ 2 := by exact_mod_cast hrsq
    have hcross := (abs_le.mp (hpr.trans hrsqQ)).1
    simp only [mul_zero, add_zero]
    linarith only [hcross, sq_nonneg ((p : ℚ) + (q : ℚ))]

end D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
