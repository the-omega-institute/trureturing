/- GID: D5/S3/Quantum/Gauge/ThreeGaugeCycleBounds
   generality: G
   mirror-B: D5/B/S3/Quantum/Gauge/ThreeGaugeCycleBounds
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Five cycle inequalities characterize simultaneous shifts of three gauge contrasts. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace D5.S3.Quantum.Gauge.ThreeGaugeCycleBounds

/-- The contrast maxima in the order 12, 21, 13, 31, 23, 32. -/
structure Contrasts where
  forward₁₂ : ℝ
  reverse₂₁ : ℝ
  forward₁₃ : ℝ
  reverse₃₁ : ℝ
  forward₂₃ : ℝ
  reverse₃₂ : ℝ

/-- Subtract a common pair of offsets from the first and second gauge readings. -/
def CanCenter (m : Contrasts) (r : ℝ) : Prop :=
  ∃ x y : ℝ,
    m.forward₁₂ - x + y ≤ r ∧ m.reverse₂₁ + x - y ≤ r ∧
    m.forward₁₃ - x ≤ r ∧ m.reverse₃₁ + x ≤ r ∧
    m.forward₂₃ - y ≤ r ∧ m.reverse₃₂ + y ≤ r

/-- The three opposite pairs and both cyclic triples bound the common radius. -/
def CycleBounds (m : Contrasts) (r : ℝ) : Prop :=
  m.forward₁₂ + m.reverse₂₁ ≤ 2*r ∧
  m.forward₁₃ + m.reverse₃₁ ≤ 2*r ∧
  m.forward₂₃ + m.reverse₃₂ ≤ 2*r ∧
  m.forward₁₂ + m.forward₂₃ + m.reverse₃₁ ≤ 3*r ∧
  m.reverse₂₁ + m.reverse₃₂ + m.forward₁₃ ≤ 3*r

/-- A single pair of offsets works for all six contrasts exactly when all cycles fit. -/
theorem canCenter_iff_cycleBounds (m : Contrasts) (r : ℝ) :
    CanCenter m r ↔
    m.forward₁₂ + m.reverse₂₁ ≤ 2*r ∧
    m.forward₁₃ + m.reverse₃₁ ≤ 2*r ∧
    m.forward₂₃ + m.reverse₃₂ ≤ 2*r ∧
    m.forward₁₂ + m.forward₂₃ + m.reverse₃₁ ≤ 3*r ∧
    m.reverse₂₁ + m.reverse₃₂ + m.forward₁₃ ≤ 3*r := by
  change CanCenter m r ↔ CycleBounds m r
  constructor
  · rintro ⟨x, y, h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁₂, h₁₃, h₂₃, h₁₂₃, h₂₁₃⟩
    let x := max (m.forward₁₃ - r) (m.forward₁₂ + m.forward₂₃ - 2*r)
    let y := max (m.forward₂₃ - r) (m.reverse₂₁ + x - r)
    have hx₁ : m.forward₁₃ - r ≤ x := le_max_left _ _
    have hx₂ : m.forward₁₂ + m.forward₂₃ - 2*r ≤ x := le_max_right _ _
    have hx₃ : x ≤ r - m.reverse₃₁ := max_le (by linarith) (by linarith)
    have hx₄ : x ≤ 2*r - m.reverse₂₁ - m.reverse₃₂ := max_le (by linarith) (by linarith)
    have hy₁ : m.forward₂₃ - r ≤ y := le_max_left _ _
    have hy₂ : m.reverse₂₁ + x - r ≤ y := le_max_right _ _
    have hy₃ : y ≤ r - m.reverse₃₂ := max_le (by linarith) (by linarith)
    have hy₄ : y ≤ x + r - m.forward₁₂ := max_le (by linarith) (by linarith)
    exact ⟨x, y, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end D5.S3.Quantum.Gauge.ThreeGaugeCycleBounds
