/- GID: D5/S3/Quantum/Measurement/Dephasing/TwoCopyCoherenceCalibration
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/TwoCopyCoherenceCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp binary calibration error from two-copy phase-average testing. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.Quantum.Measurement.Dephasing.TwoCopyCoherenceCalibration

/-- A binary response constrained by the phase-average comparison with the
maximally mixed pair. The width is the largest off-diagonal population mass.
For iid copies, the optimizing response scores the symmetric off-diagonal
projection with weight two thirds of the dephasing scale. -/
theorem feasible_error_iff {State Test : Type*} [Fintype Test] [Nonempty Test]
    (mixed : State) (flat : Test → State)
    (population coherence : State → ℝ) (width gain error : ℝ)
    (hgain₀ : 0 ≤ gain) (hgain₁ : gain ≤ 1) (hwidth : width ≤ 1)
    (hcoherence : ∀ s, 0 ≤ coherence s)
    (hpopulation : ∀ s, coherence s ≤ population s)
    (hrange : ∀ s, population s ≤ width)
    (hmixed : coherence mixed = 0) (hmixedPop : population mixed = width)
    (hflat : ∀ t, coherence (flat t) = width) :
    (∃ accept : State → ℝ,
      (∀ s, 0 ≤ accept s ∧ accept s ≤ 1) ∧
      (∑ t, accept (flat t)) ≤ 2 * (Fintype.card Test : ℝ) * accept mixed ∧
      ∀ s, |accept s - gain * coherence s| ≤ error) ↔ gain * width / 3 ≤ error := by
  have hcount : 0 < (Fintype.card Test : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨accept, _, hcompare, herror⟩
    have hflatLower (t : Test) : gain * width - error ≤ accept (flat t) := by
      have hl := (abs_le.mp (herror (flat t))).1
      rw [hflat t] at hl
      linarith
    have hsum : (Fintype.card Test : ℝ) * (gain * width - error) ≤
        ∑ t, accept (flat t) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) fun t _ => hflatLower t)
    have hscaled := hsum.trans hcompare
    have hfloor : gain * width - error ≤ 2 * accept mixed := by
      apply le_of_mul_le_mul_left ?_ hcount
      linarith only [hscaled]
    have hmixedUpper := (abs_le.mp (herror mixed)).2
    rw [hmixed, mul_zero, sub_zero] at hmixedUpper
    linarith only [hfloor, hmixedUpper]
  · intro herror
    have hflatPop (t : Test) : population (flat t) = width := by
      apply le_antisymm (hrange _)
      simpa [hflat t] using hpopulation (flat t)
    refine ⟨fun s => gain * (population s + coherence s) / 3, ?_, ?_, ?_⟩
    · intro s
      have hp := (hcoherence s).trans (hpopulation s)
      have hsum₀ := add_nonneg hp (hcoherence s)
      have hsum₁ : population s + coherence s ≤ 2 := by
        have hb := (hrange s).trans hwidth
        have hc := (hpopulation s).trans hb
        linarith
      constructor
      · positivity
      · have hb := mul_le_of_le_one_left hsum₀ hgain₁
        linarith
    · simp only [hflatPop, hflat, hmixedPop, hmixed, add_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      apply le_of_eq
      ring
    · intro s
      have hleft : -width ≤ population s - 2 * coherence s := by
        linarith only [hpopulation s, hrange s]
      have hright : population s - 2 * coherence s ≤ width := by
        linarith only [hcoherence s, hrange s]
      have hl := mul_le_mul_of_nonneg_left hleft hgain₀
      have hr := mul_le_mul_of_nonneg_left hright hgain₀
      apply le_trans _ herror
      rw [abs_le]
      constructor <;> linarith only [hl, hr]

end D5.S3.Quantum.Measurement.Dephasing.TwoCopyCoherenceCalibration
