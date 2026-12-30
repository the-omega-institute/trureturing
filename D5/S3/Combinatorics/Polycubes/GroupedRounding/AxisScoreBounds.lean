/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisScoreBounds
   generality: I
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cover rows and their signed-axis scores have equivalent constraints. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset

/-! Score bounds for a finite cover of labelled axes. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisScoreBounds

open Finset FourAxisOddRadiusOnset

theorem signed_row_image_iff {k : ℕ} {R : Type*} [Ring R] [LE R]
    (M : Finset (Finset (Fin k))) (x : Fin k → R) (z : R) :
    (∀ σ ∈ M.image (fun S i => if i ∈ S then (1 : ℤ) else -1),
      z ≤ ∑ i, (σ i : R) * x i) ↔ ∀ S ∈ M, z ≤ signedAxisScore S x := by
  constructor
  · intro score S hS
    simpa [signedAxisScore, apply_ite] using score _ (mem_image_of_mem _ hS)
  · intro score σ hσ
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hσ
    simpa [signedAxisScore, apply_ite] using score S hS

theorem abs_signed_axis_score_le {k : ℕ} (x : Fin k → ℝ) (r : ℝ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ r) (S : Finset (Fin k)) :
    |signedAxisScore S x| ≤ (k : ℝ) * r := by
  unfold signedAxisScore
  calc
    _ ≤ ∑ i : Fin k, |(if i ∈ S then 1 else -1) * x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, r := by
      apply sum_le_sum
      intro i _
      by_cases member : i ∈ S <;> simpa [member, abs_of_nonneg (box i).1] using (box i).2
    _ = _ := by simp

end D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisScoreBounds
