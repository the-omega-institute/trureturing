/- GID: D5/S3/Quantum/Measurement/Dephasing/CubeEdgePhaseRates
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/CubeEdgePhaseRates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp interval for a common nonedge rate from three directional cube edge rates. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Directional power budgets for independent cube edges

Each direction carries a common and a differential mode. The nonedge rate is
their total power. A directional edge rate subtracts its common power and
adds its differential power. Eliminating the six powers leaves three triangle
inequalities and an interval whose endpoints are both attainable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.Dephasing.CubeEdgePhaseRates

/-- The sharp projection of the nonnegative power budget onto measured rates. -/
theorem edge_power_iff (a b c r : ℝ) :
    (∃ p q u v x y : ℝ,
      (0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ x ∧ 0 ≤ y) ∧
      r = p + q + u + v + x + y ∧
      a = r - p + q ∧ b = r - u + v ∧ c = r - x + y) ↔
    a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧
      max ((a + b + c) / 4) ((a + b + c) / 2 - min a (min b c)) ≤ r ∧
      r ≤ (a + b + c) / 2 := by
  constructor
  · rintro ⟨p, q, u, v, x, y, ⟨hp, hq, hu, hv, hx, hy⟩, hr, ha, hb, hc⟩
    refine ⟨by linarith, by linarith, by linarith, max_le (by linarith) ?_, by linarith⟩
    have hm : (a + b + c) / 2 - r ≤ min a (min b c) :=
      le_min (by linarith) (le_min (by linarith) (by linarith))
    linarith only [hm]
  · rintro ⟨ha, hb, hc, hlow, hhigh⟩
    obtain ⟨hquarter, hmin⟩ := max_le_iff.mp hlow
    have hma := min_le_left a (min b c)
    have hmb := (min_le_right a (min b c)).trans (min_le_left b c)
    have hmc := (min_le_right a (min b c)).trans (min_le_right b c)
    have hsum : |r - a| + |r - b| + |r - c| ≤ r := by
      rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
      simp only [max_def]
      split_ifs <;> linarith
    let h := r - |r - b| - |r - c|
    have h₁ : |r - a| ≤ h := by unfold h; linarith only [hsum]
    obtain ⟨hal, hau⟩ := abs_le.mp h₁
    obtain ⟨hbl, hbu⟩ := abs_le.mp (le_refl |r - b|)
    obtain ⟨hcl, hcu⟩ := abs_le.mp (le_refl |r - c|)
    refine ⟨(h + (r - a)) / 2, (h - (r - a)) / 2,
      (|r - b| + (r - b)) / 2, (|r - b| - (r - b)) / 2,
      (|r - c| + (r - c)) / 2, (|r - c| - (r - c)) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by linarith only [hal], by linarith only [hau],
        by linarith only [hbl], by linarith only [hbu],
        by linarith only [hcl], by linarith only [hcu]⟩
    · unfold h
      linarith only
    · linarith only
    · linarith only
    · linarith only

end D5.S3.Quantum.Measurement.Dephasing.CubeEdgePhaseRates
