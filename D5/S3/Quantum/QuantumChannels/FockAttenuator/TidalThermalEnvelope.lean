/- GID: D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalThermalEnvelope
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FockAttenuator/TidalThermalEnvelope
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: []
   utility: none
   digest: The reciprocal tidal envelope is bounded by the exact thermal ratio maximum with equality only at zero cross damping and optimal duration. -/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio

open Set

namespace D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope

open TidalNoiseRatio

noncomputable section

def envelope (a x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-((1 - a) * x)) / (1 - Real.exp (-x))

private theorem scaled_ratio {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    ratio ((1 - a) * x) / (1 - a) ^ 2 =
      x ^ 2 * Real.exp (-((1 - a) * x)) / (1 - Real.exp (-((1 - a) * x))) := by
  have hscale : 0 < 1 - a := sub_pos.mpr ha
  have hu : 0 < (1 - a) * x := mul_pos hscale hx
  have he : 1 < Real.exp ((1 - a) * x) := Real.one_lt_exp_iff.mpr hu
  unfold ratio
  rw [Real.exp_neg]
  field_simp [hscale.ne', (sub_pos.mpr he).ne']

theorem classification :
    ∃ r ∈ Ioo (1 : ℝ) 2,
      (∀ y > 0, 2 * (1 - Real.exp (-y)) = y ↔ y = r) ∧
      ∀ (a x : ℝ), 0 ≤ a → a < 1 → 0 < x →
        envelope a x ≤ ratio r / (1 - a) ^ 2 ∧
        (envelope a x = ratio r / (1 - a) ^ 2 ↔ a = 0 ∧ x = r) := by
  obtain ⟨r, hr, hroot, hmax⟩ := TidalNoiseRatio.classification
  refine ⟨r, hr, hroot, ?_⟩
  intro a x ha0 ha1 hx
  rcases eq_or_lt_of_le ha0 with ha0 | ha0
  · subst a
    have hzero : envelope 0 x = ratio x := by
      simpa [envelope] using (scaled_ratio (a := 0) zero_lt_one hx).symm
    simpa [hzero] using hmax x hx
  · let u : ℝ := (1 - a) * x
    have hsub : 0 < 1 - a := sub_pos.mpr ha1
    have hu : 0 < u := mul_pos hsub hx
    have hux : u < x := by
      dsimp [u]
      nlinarith [mul_pos ha0 hx]
    have hdenu : 0 < 1 - Real.exp (-u) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
    have hden : 1 - Real.exp (-u) < 1 - Real.exp (-x) := by
      exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hux)) 1
    have hnum : 0 < x ^ 2 * Real.exp (-u) :=
      mul_pos (sq_pos_of_pos hx) (Real.exp_pos _)
    have hlt : envelope a x < ratio r / (1 - a) ^ 2 := calc
      envelope a x < ratio u / (1 - a) ^ 2 := by
        rw [scaled_ratio ha1 hx]
        exact div_lt_div_of_pos_left hnum hdenu hden
      _ ≤ ratio r / (1 - a) ^ 2 :=
        div_le_div_of_nonneg_right (hmax u hu).1 (sq_nonneg _)
    exact ⟨hlt.le, ⟨fun he => (hlt.ne he).elim, fun he => (ha0.ne' he.1).elim⟩⟩

end

end D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope
