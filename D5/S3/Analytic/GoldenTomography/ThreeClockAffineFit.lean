/- GID: D5/S3/Analytic/GoldenTomography/ThreeClockAffineFit
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/ThreeClockAffineFit
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: The uniform affine fitting error at three ordered clocks equals half the absolute chord defect. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

compile_only_with_mathlib

namespace D5.S3.Analytic.GoldenTomography.ThreeClockAffineFit

/-- The middle clock has barycentric coordinate `θ` between the outer clocks.
The two endpoint values parameterize every affine fit. Shifting the chord by
half its signed defect at the middle clock attains the uniform error bound. -/
theorem three_clock_affine_fit_iff {θ a b c ε : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (∃ u v : ℝ, |u - a| ≤ ε ∧ |(1 - θ) * u + θ * v - b| ≤ ε ∧ |v - c| ≤ ε) ↔
      |b - ((1 - θ) * a + θ * c)| ≤ 2 * ε := by
  constructor
  · rintro ⟨u, v, hu, hm, hv⟩
    rw [abs_le] at hu hm hv ⊢
    have hleft := sub_nonneg.mpr hθ₁
    let e := (1 - θ) * (u - a) + θ * (v - c)
    have hlo : -ε ≤ e := calc
      -ε = (1 - θ) * (-ε) + θ * (-ε) := by ring
      _ ≤ e := add_le_add (mul_le_mul_of_nonneg_left hu.1 hleft)
        (mul_le_mul_of_nonneg_left hv.1 hθ₀)
    have hhi : e ≤ ε := calc
      e ≤ (1 - θ) * ε + θ * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hu.2 hleft)
          (mul_le_mul_of_nonneg_left hv.2 hθ₀)
      _ = ε := by ring
    have he : e = ((1 - θ) * u + θ * v - b) + (b - ((1 - θ) * a + θ * c)) := by
      dsimp [e]
      ring
    rw [he] at hlo hhi
    exact ⟨by linarith only [hlo, hm.2], by linarith only [hhi, hm.1]⟩
  · intro h
    let d := (b - ((1 - θ) * a + θ * c)) / 2
    rw [abs_le] at h
    have hd : |d| ≤ ε := by
      apply abs_le.mpr
      dsimp [d]
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    have hmiddle : (1 - θ) * (a + d) + θ * (c + d) - b = -d := by
      dsimp [d]
      ring
    have hend (t : ℝ) : t + d - t = d := by ring
    refine ⟨a + d, c + d, ?_, ?_, ?_⟩
    · simpa only [hend] using hd
    · simpa only [hmiddle, abs_neg] using hd
    · simpa only [hend] using hd

end D5.S3.Analytic.GoldenTomography.ThreeClockAffineFit
