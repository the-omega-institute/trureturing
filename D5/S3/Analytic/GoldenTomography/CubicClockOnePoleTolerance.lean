/- GID: D5/S3/Analytic/GoldenTomography/CubicClockOnePoleTolerance
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/CubicClockOnePoleTolerance
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Exact real-clock tolerance for a single pole fitted to the conjugate cubic clocks. -/

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

compile_only_with_mathlib

/-!
# The one-pole obstruction at the real cubic clock

At a nonreal cubic clock the interpolant has two independent real coordinates.
They are equivalent to the consecutive differences of the three coefficients.
Fix those differences to determine a unique one-pole fit, then compare the
real-clock response with the sum of the three original coefficients.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The exact conjugate pair fixes a positive one-pole fit. At the real clock its
absolute error is three times the absolute Hankel determinant divided by the second
difference of the three interpolating coefficients. -/
theorem cubic_clock_one_pole_tolerance {m₀ m₁ m₂ t w ε : K}
    (hd : 0 < m₀ - m₁) (hh : 0 < m₀ - 2 * m₁ + m₂) (he : 0 < m₀ - m₂) :
    (-1 < t ∧ t < 1 ∧ 0 < w ∧
      w * (1 - t) = m₀ - m₁ ∧ w * t * (1 - t) = m₁ - m₂ ∧
      |(m₀ + m₁ + m₂) - w * (1 + t + t ^ 2)| ≤ ε) ↔
    t = (m₁ - m₂) / (m₀ - m₁) ∧
      w = (m₀ - m₁) ^ 2 / (m₀ - 2 * m₁ + m₂) ∧
      |3 * (m₀ * m₂ - m₁ ^ 2) / (m₀ - 2 * m₁ + m₂)| ≤ ε := by
  let d := m₀ - m₁
  let n := m₁ - m₂
  let h := m₀ - 2 * m₁ + m₂
  change (-1 < t ∧ t < 1 ∧ 0 < w ∧ w * (1 - t) = d ∧ w * t * (1 - t) = n ∧
    |(m₀ + m₁ + m₂) - w * (1 + t + t ^ 2)| ≤ ε) ↔
    t = n / d ∧ w = d ^ 2 / h ∧ |3 * (m₀ * m₂ - m₁ ^ 2) / h| ≤ ε
  have hd' : 0 < d := hd
  have hh' : 0 < h := hh
  have hdiff : h = d - n := by dsimp [h, d, n]; ring
  have hsum : 0 < d + n := by dsimp [d, n]; linarith
  have gap (h₀ : w * (1 - t) = d) (h₁ : w * t * (1 - t) = n)
      (hw : w = d ^ 2 / h) :
      (m₀ + m₁ + m₂) - w * (1 + t + t ^ 2) = 3 * (m₀ * m₂ - m₁ ^ 2) / h := by
    calc
      (m₀ + m₁ + m₂) - w * (1 + t + t ^ 2) =
          3 * (m₀ - w) + (2 * (w * (1 - t)) + w * t * (1 - t)) - (2 * d + n) := by
        dsimp [d, n]
        ring
      _ = 3 * (m₀ - w) := by rw [h₀, h₁]; ring
      _ = _ := by
        rw [hw]
        field_simp [hh'.ne'] <;> (dsimp [d, h]; ring)
  constructor
  · rintro ⟨_, _, _, h₀, h₁, herr⟩
    have ht : t = n / d := by
      apply (eq_div_iff hd'.ne').mpr
      calc
        t * d = t * (w * (1 - t)) := by rw [h₀]
        _ = w * t * (1 - t) := by ring
        _ = n := h₁
    have hdw : w * h = d ^ 2 := by
      rw [hdiff, ← h₀, ← h₁]
      ring
    have hw : w = d ^ 2 / h := (eq_div_iff hh'.ne').mpr hdw
    exact ⟨ht, hw, by rw [← gap h₀ h₁ hw]; exact herr⟩
  · rintro ⟨ht, hw, herr⟩
    have h₀ : w * (1 - t) = d := by
      have hratio : 1 - n / d = h / d := by
        apply (eq_div_iff hd'.ne').mpr
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hd'.ne', hdiff]
      rw [ht, hw, hratio]
      field_simp [hd'.ne', hh'.ne'] <;> ring
    have h₁ : w * t * (1 - t) = n := by
      calc
        w * t * (1 - t) = (w * (1 - t)) * t := by ring
        _ = n := by
          rw [h₀, ht, mul_comm]
          exact div_mul_cancel₀ _ hd'.ne'
    refine ⟨?_, ?_, ?_, h₀, h₁, by rw [gap h₀ h₁ hw]; exact herr⟩
    · rw [ht, lt_div_iff₀ hd', neg_one_mul]
      linarith only [hsum]
    · rw [ht, div_lt_iff₀ hd', one_mul]
      exact sub_pos.mp (hdiff ▸ hh')
    · rw [hw]; exact div_pos (pow_pos hd' _) hh'

end D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance

#print axioms D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance.cubic_clock_one_pole_tolerance
