import D5.S3.Quantum.AURICOmega.TwoChartCayleyTrial
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace CayleyHopfChordTrial

noncomputable def scale (u h : ℝ) : ℝ := u^2 + h^2 + 1/4

theorem scale_pos (u h : ℝ) : 0 < scale u h := by
  unfold scale
  nlinarith [sq_nonneg u, sq_nonneg h]

noncomputable def first (u h : ℝ) : ℝ := 1 - 1 / (2 * scale u h)
noncomputable def second (u h : ℝ) : ℝ := h / scale u h
noncomputable def third (u h : ℝ) : ℝ := u / scale u h

theorem unit_readout (u h : ℝ) :
    first u h ^ 2 + second u h ^ 2 + third u h ^ 2 = 1 := by
  have hs := (scale_pos u h).ne'
  unfold first second third
  field_simp [hs]
  unfold scale
  ring

theorem inverse_readout (u h : ℝ) :
    third u h / (2 * (1 - first u h)) = u ∧
      second u h / (2 * (1 - first u h)) = h := by
  have hs := (scale_pos u h).ne'
  have hd : 2 * (1 - first u h) = 1 / scale u h := by
    unfold first
    field_simp [hs]
    <;> ring
  rw [hd]
  unfold third second
  constructor <;> field_simp [hs] <;> ring

theorem squared_chord (u h v k : ℝ) :
    (first u h - first v k)^2 + (second u h - second v k)^2 +
      (third u h - third v k)^2 = ((u-v)^2+(h-k)^2)/(scale u h * scale v k) := by
  have hs := (scale_pos u h).ne'
  have ht := (scale_pos v k).ne'
  unfold first second third
  field_simp [hs, ht]
  unfold scale
  ring

example (u h : ℝ) : third u h = TwoChartCayleyTrial.reading u (h^2 + 1/4) := by
  unfold third scale TwoChartCayleyTrial.reading
  ring_nf

#print axioms unit_readout
#print axioms inverse_readout
#print axioms squared_chord

end CayleyHopfChordTrial
