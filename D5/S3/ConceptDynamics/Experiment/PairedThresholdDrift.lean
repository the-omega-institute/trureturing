/- GID: D5/S3/ConceptDynamics/Experiment/PairedThresholdDrift
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/PairedThresholdDrift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp one-sided threshold drift under paired displacement and fixed faults. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith

/-! Paired analog readings give an exact upper envelope for a strict threshold event. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.ConceptDynamics.Experiment.PairedThresholdDrift

open Classical in
/-- Weight of the strict upper-threshold event in a finite trial space. -/
noncomputable def thresholdMass {I : Type*} [Fintype I]
    (weight score : I → ℝ) (threshold : ℝ) : ℝ :=
  ∑ i, if threshold < score i then weight i else 0

open Classical in
/-- The greatest possible increase counts the reference trials below or at the threshold
that can cross under the displacement bound, together with the flagged reference trials
below or at the threshold. The fault set is fixed in the paired trial space. -/
theorem greatest_threshold_drift {I : Type*} [Fintype I]
    (weight reference : I → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (fault : I → Prop) (threshold radius : ℝ) (radius_nonneg : 0 ≤ radius) :
    IsGreatest
      { drift : ℝ | ∃ observed : I → ℝ,
        (∀ i, ¬ fault i → |observed i - reference i| ≤ radius) ∧
        thresholdMass weight observed threshold - thresholdMass weight reference threshold = drift }
      (∑ i, if reference i ≤ threshold ∧ (fault i ∨ threshold - radius < reference i)
        then weight i else 0) := by
  let upper i := if reference i ≤ threshold ∧ (fault i ∨ threshold - radius < reference i)
    then weight i else 0
  let maximizing i := if fault i then max (threshold + 1) (reference i + radius)
    else reference i + radius
  have maximizing_above i :
      threshold < maximizing i ↔ fault i ∨ threshold - radius < reference i := by
    by_cases flagged : fault i
    · simp only [maximizing, ite_eq_left flagged, flagged, true_or, iff_true]
      exact (by linarith : threshold < threshold + 1).trans_le (le_max_left _ _)
    · simp only [maximizing, ite_eq_right flagged, flagged, false_or]
      constructor <;> intro h <;> linarith
  have no_drop i (h : threshold < reference i) : threshold < maximizing i :=
    (maximizing_above i).2 (Or.inr (by linarith))
  constructor
  · change ∃ observed : I → ℝ, _ ∧ _ = ∑ i, upper i
    refine ⟨maximizing, ?_, ?_⟩
    · intro i h
      simp [maximizing, h, abs_of_nonneg radius_nonneg]
    · unfold thresholdMass
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases above : threshold < reference i
      · simp [above, no_drop i above, upper, not_le.mpr above]
      · simp [above, maximizing_above i, upper, le_of_not_gt above]
  · intro drift hdrift
    obtain ⟨observed, admissible, hvalue⟩ := hdrift
    change drift ≤ ∑ i, upper i
    rw [← hvalue, thresholdMass, thresholdMass, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases above : threshold < reference i
    · by_cases observedAbove : threshold < observed i
      · simp [above, observedAbove, upper, not_le.mpr above]
      · simpa [above, observedAbove, upper, not_le.mpr above] using nonnegative i
    · by_cases observedAbove : threshold < observed i
      · have can_cross : fault i ∨ threshold - radius < reference i := by
          by_cases flagged : fault i
          · exact Or.inl flagged
          · have h := (abs_le.mp (admissible i flagged)).2
            exact Or.inr (by linarith)
        simp [above, observedAbove, upper, le_of_not_gt above, can_cross]
      · simp only [above, observedAbove, if_false, sub_self, upper]
        split
        · exact nonnegative i
        · exact le_rfl

end D5.S3.ConceptDynamics.Experiment.PairedThresholdDrift
