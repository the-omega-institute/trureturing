/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisScoreBounds
   generality: I
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cover rows admit signed-axis score bounds and exact grid recovery for distinct masks. -/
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

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open ParityScoreRounding FourAxisOddRadiusOnset

theorem grid_score_iff_axis_labels_of_distinct_masks {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (distinct : Function.Injective (mask M))
    (r : ℕ) (z : ℤ) :
    achieves (groupedBest M r rows) z ↔
      ∃ x : Fin k → ℤ, (∀ i, parityOK (r % 2 : ℕ) r (x i)) ∧
        ∀ S ∈ M, z ≤ signedAxisScore S x := by
  let group (i : Fin k) : ↥(groups M) := ⟨mask M i, mem_image_of_mem _ (mem_univ _)⟩
  let groupEquiv : Fin k ≃ ↥(groups M) := Equiv.ofBijective group ⟨by
    intro i j eq
    exact distinct (congrArg Subtype.val eq), by
    rintro ⟨G, hG⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hG
    exact ⟨i, rfl⟩⟩
  have singleton (i : Fin k) : axesAt M (group i).val = {i} := by
    ext j
    simp only [axesAt, mem_filter, mem_univ, true_and, mem_singleton]
    change mask M j = mask M i ↔ j = i
    exact ⟨fun eq => distinct eq, fun eq => congrArg (mask M) eq⟩
  refine ⟨?_, fun ⟨x, box, score⟩ =>
    grouped_grid_score_of_axis_labels M r rows complete z x box score⟩
  intro achievesScore
  obtain ⟨y, box, scores⟩ := (groupedBest_correct M r rows complete z).mp achievesScore
  let x (i : Fin k) := y (group i).val
  refine ⟨x, fun i => ?_, fun S hS => ?_⟩
  · simpa [parityOK, x, low, high, singleton] using box _ (group i).property
  · have lower := scores S hS
    rw [← sum_attach, attach_eq_univ, ← groupEquiv.sum_comp] at lower
    apply lower.trans_eq
    unfold signedAxisScore
    apply sum_congr rfl
    intro i _
    change (if S ∈ mask M i then (1 : ℤ) else -1) * x i = _
    simp [mask, hS]


end D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisScoreBounds
