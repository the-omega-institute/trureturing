/- GID: D5/S3/Quantum/AURICOmega/SignedReadingContrast
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/SignedReadingContrast
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify the rational reading differences of a signed normalized three-point Gram form. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Ring.Rat
meta import Mathlib.Tactic.Linarith.Frontend
meta import Mathlib.Tactic.Ring.Basic

compile_only_with_mathlib

public section

namespace D5.S3.Quantum.AURICOmega.SignedReadingContrast

/-- For a normalized three-point rational Gram form with signed probe readings,
the possible differences at mutual reading `r` have square at most `2 * (1 - r)`,
with `-1 ≤ r`. The converse uses the centered readings `d / 2` and `-d / 2`. -/
theorem exists_signed_readings_iff (r d : ℚ) :
    (∃ a b : ℚ, a - b = d ∧
      ∀ x y z : ℚ, 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 +
        2 * (r * x * y + a * x * z + b * y * z)) ↔
      -1 ≤ r ∧ d ^ 2 ≤ 2 * (1 - r) := by
  constructor
  · rintro ⟨a, b, hab, hgram⟩
    have hmutual := hgram 1 1 0
    have hgap := hgram 1 (-1) (-d)
    constructor
    · nlinarith only [hmutual]
    · rw [← hab] at hgap ⊢
      nlinarith only [hgap]
  · rintro ⟨hr, hd⟩
    have hr' : 0 ≤ (1 + r) / 2 := by linarith only [hr]
    have hgap : 0 ≤ (2 * (1 - r) - d ^ 2) / 4 := by linarith only [hd]
    refine ⟨d / 2, -(d / 2), by ring1, ?_⟩
    intro x y z
    have hs : 0 ≤ (z + d * (x - y) / 2) ^ 2 := sq_nonneg _
    have hp : 0 ≤ (1 + r) / 2 * (x + y) ^ 2 :=
      mul_nonneg hr' (sq_nonneg _)
    have hq : 0 ≤ (2 * (1 - r) - d ^ 2) / 4 * (x - y) ^ 2 :=
      mul_nonneg hgap (sq_nonneg _)
    nlinarith only [hs, hp, hq]

end D5.S3.Quantum.AURICOmega.SignedReadingContrast
