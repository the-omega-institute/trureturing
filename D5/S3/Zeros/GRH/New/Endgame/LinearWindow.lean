/- GID: D5/S3/Zeros/GRH/New/Endgame/LinearWindow
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Endgame/LinearWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed factorial moments give a uniformly good scale in a linear window. -/

import OmegaMath.Analysis.LinearMomentWindow

set_option autoImplicit false

/-! Signed factorial moments select a good scale in a uniform linear window. -/

open Filter Nat Real Set MeasureTheory Topology

/-- Exponential envelopes and signed factorial moments give a linear second-scale
window, uniformly over coefficients between zero and exp(t). -/
lemma exists_linear_window_sub_mul_le {E E' : ℝ → ℝ}
    (moments : ∃ R ∈ Ioo (3 : ℝ) 4,
      (∀ᶠ t in atTop, (∀ v ≥ 0, |E v| ≤ t * v.exp) ∧ ∀ k : ℕ,
        IntegrableOn (fun v ↦ v ^ k * exp (-3 * v) * E v) (Ioi 0) ∧
        |∫ v in Ioi 0, v ^ k * exp (-3 * v) * E v| ≤ k ! * t / R ^ k) ∧
      (∀ᶠ t in atTop, (∀ v ≥ 0, |E' v| ≤ t * v.exp) ∧ ∀ k : ℕ,
        IntegrableOn (fun v ↦ v ^ k * exp (-3 * v) * E' v) (Ioi 0) ∧
        |∫ v in Ioi 0, v ^ k * exp (-3 * v) * E' v| ≤ k ! * t / R ^ k)) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ t in atTop,
      ∀ X ∈ Icc 0 t.exp, ∃ u ∈ Icc t (C * t), E u - X * E' u ≤ (-t).exp :=
  Omega.Analysis.exists_linear_window_of_signed_moments moments
