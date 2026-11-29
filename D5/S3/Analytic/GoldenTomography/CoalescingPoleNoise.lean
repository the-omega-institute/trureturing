/- GID: D5/S3/Analytic/GoldenTomography/CoalescingPoleNoise
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/CoalescingPoleNoise
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: The least exterior clock gives the exact common noise threshold for splitting a pole. -/

import OmegaBuild.Commands
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

compile_only_with_mathlib

/-!
# Noise thresholds for coalescing poles

The merged response has residue `m` at zero. The split response has residues
`m / 2` at `±t`. Both responses have the same constant offset.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.GoldenTomography.CoalescingPoleNoise

private noncomputable def merged (a m x : ℝ) : ℝ := a + m / x

private noncomputable def split (a m t x : ℝ) : ℝ :=
  a + (m / 2) / (x - t) + (m / 2) / (x + t)

private theorem gap {a m t x : ℝ} (ht : 0 < t) (hx : t < x) :
    split a m t x - merged a m x = m * t ^ 2 / (x * (x - t) * (x + t)) := by
  have hx0 : 0 < x := ht.trans hx
  unfold split merged
  field_simp [hx0.ne', (sub_pos.mpr hx).ne', (add_pos hx0 ht).ne']
  <;> ring

/-- A shared noisy reading exists precisely at and above half the response gap
at the least sampled clock. The clock set may be finite or a full half-line. -/
theorem coalescing_pole_noise_iff (C : ℝ → Prop) {a m t x₀ ε : ℝ}
    (hm : 0 < m) (ht : 0 < t) (hx₀ : t < x₀) (hmem : C x₀)
    (hleast : ∀ x, C x → x₀ ≤ x) :
    (∃ y : ℝ → ℝ, ∀ x, C x →
      |y x - (a + m / x)| ≤ ε ∧
      |y x - (a + (m / 2) / (x - t) + (m / 2) / (x + t))| ≤ ε) ↔
      m * t ^ 2 / (2 * x₀ * (x₀ - t) * (x₀ + t)) ≤ ε := by
  change (∃ y : ℝ → ℝ, ∀ x, C x →
    |y x - merged a m x| ≤ ε ∧ |y x - split a m t x| ≤ ε) ↔ _
  let d (x : ℝ) := x * (x - t) * (x + t)
  have hdpos (x : ℝ) (hx : t < x) : 0 < d x := by
    exact mul_pos (mul_pos (ht.trans hx) (sub_pos.mpr hx)) (add_pos (ht.trans hx) ht)
  have hhalf : m * t ^ 2 / (2 * x₀ * (x₀ - t) * (x₀ + t)) =
      (split a m t x₀ - merged a m x₀) / 2 := by
    rw [gap ht hx₀, ← div_mul_eq_div_div]
    congr 1
    ring
  rw [hhalf]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h₁, h₂⟩ := hy x₀ hmem
    have h₁' := (abs_le.mp h₁).2
    have h₂' := (abs_le.mp h₂).1
    linarith
  · intro hε
    refine ⟨fun x => (merged a m x + split a m t x) / 2, fun x hxC => ?_⟩
    have hx := hleast x hxC
    have htx := hx₀.trans_le hx
    have hdle : d x₀ ≤ d x := by
      dsimp only [d]
      exact mul_le_mul
        (mul_le_mul hx (sub_le_sub_right hx t) (sub_nonneg.mpr htx.le)
          (ht.trans hx₀).le)
        (add_le_add_right hx t) (add_nonneg (ht.trans htx).le ht.le)
        (mul_nonneg (ht.trans hx₀).le (sub_nonneg.mpr hx₀.le))
    have hnum : 0 ≤ m * t ^ 2 := mul_nonneg hm.le (sq_nonneg t)
    have hgap : 0 ≤ split a m t x - merged a m x := by
      rw [gap ht htx]
      exact div_nonneg hnum (hdpos x htx).le
    have hgap_le : split a m t x - merged a m x ≤ split a m t x₀ - merged a m x₀ := by
      rw [gap ht htx, gap ht hx₀]
      exact div_le_div_of_nonneg_left hnum (hdpos x₀ hx₀) hdle
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end D5.S3.Analytic.GoldenTomography.CoalescingPoleNoise
