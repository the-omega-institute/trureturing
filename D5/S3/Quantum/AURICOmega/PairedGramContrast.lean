/- GID: D5/S3/Quantum/AURICOmega/PairedGramContrast
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/PairedGramContrast
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify the mixed contrast of two pairs in normalized rational Gram forms. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.QuadraticDiscriminant
meta import Mathlib.Tactic.Linarith.Frontend
meta import Mathlib.Tactic.Ring.Basic

compile_only_with_mathlib

public section

namespace D5.S3.Quantum.AURICOmega.PairedGramContrast

/-!
Omega original.

A rational four-point Gram form with fixed within-pair readings realizes every signed
mixed contrast allowed by the quadratic form on the two pair differences.
-/

/-- The mixed contrast of two pairs has an exact rational range at fixed within-pair
readings. The four cross readings may have either sign. -/
theorem exists_paired_contrast_iff (r s d : ℚ) :
    (∃ a b c e : ℚ, a - b - c + e = d ∧
      ∀ p q u v : ℚ, 0 ≤ p ^ 2 + q ^ 2 + u ^ 2 + v ^ 2 +
        2 * (r * p * q + s * u * v + a * p * u + b * p * v + c * q * u + e * q * v)) ↔
      -1 ≤ r ∧ r ≤ 1 ∧ -1 ≤ s ∧ s ≤ 1 ∧ d ^ 2 ≤ 4 * (1 - r) * (1 - s) := by
  constructor
  · rintro ⟨a, b, c, e, hd, hgram⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith only [hgram 1 1 0 0]
    · nlinarith only [hgram 1 (-1) 0 0]
    · nlinarith only [hgram 0 0 1 1]
    · nlinarith only [hgram 0 0 1 (-1)]
    · have hpoly (t : ℚ) : 0 ≤ 2 * (1 - r) * (t * t) + (2 * d) * t + 2 * (1 - s) := by
        rw [← hd]
        convert hgram t (-t) 1 (-1) using 1 <;> ring
      have hdisc := discrim_le_zero hpoly
      rw [discrim] at hdisc
      nlinarith only [hdisc]
  · rintro ⟨hr, hr', hs, hs', hd⟩
    refine ⟨d / 4, -d / 4, -d / 4, d / 4, by ring, ?_⟩
    let A : ℚ := (1 - r) / 2
    let B : ℚ := (1 - s) / 2
    let C : ℚ := d / 4
    have hA : 0 ≤ A := by dsimp [A]; linarith only [hr']
    have hB : 0 ≤ B := by dsimp [B]; linarith only [hs']
    have hdet : C ^ 2 ≤ A * B := by dsimp [A, B, C]; nlinarith only [hd]
    have contrast_nonneg (x y : ℚ) : 0 ≤ A * x ^ 2 + 2 * C * x * y + B * y ^ 2 := by
      rcases hA.eq_or_lt with hzero | hpos
      · have hC : C = 0 := by
          rw [← hzero, zero_mul] at hdet
          exact sq_eq_zero_iff.mp (le_antisymm hdet (sq_nonneg C))
        simpa only [← hzero, hC, zero_mul, mul_zero, zero_add] using
          mul_nonneg hB (sq_nonneg y)
      · apply (mul_nonneg_iff_of_pos_left hpos).mp
        calc
          0 ≤ (A * x + C * y) ^ 2 + (A * B - C ^ 2) * y ^ 2 :=
            add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y))
          _ = A * (A * x ^ 2 + 2 * C * x * y + B * y ^ 2) := by ring
    intro p q u v
    have hp : 0 ≤ (1 + r) / 2 := by linarith only [hr]
    have hq : 0 ≤ (1 + s) / 2 := by linarith only [hs]
    calc
      0 ≤ (1 + r) / 2 * (p + q) ^ 2 + (1 + s) / 2 * (u + v) ^ 2 +
          (A * (p - q) ^ 2 + 2 * C * (p - q) * (u - v) + B * (u - v) ^ 2) :=
        add_nonneg (add_nonneg (mul_nonneg hp (sq_nonneg _)) (mul_nonneg hq (sq_nonneg _)))
          (contrast_nonneg (p - q) (u - v))
      _ = _ := by dsimp [A, B, C]; ring

end D5.S3.Quantum.AURICOmega.PairedGramContrast
