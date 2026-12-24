/- GID: D5/S3/Combinatorics/Permutation/LinFu/Permutations/SplitThresholds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Permutations/SplitThresholds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The global ascent-top constraint translates to local rank thresholds. -/

import D5.S3.Combinatorics.Permutation.LinFu.Permutations.AscentThresholds
import D5.S3.Combinatorics.Permutation.LinFu.Permutations.MinimumSplit

/-! The global ascent-top constraint translates to local rank thresholds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu

private theorem ascentsAbove_splice_iff {L R : List ℕ} (t : ℕ)
    (hL : ∀ x ∈ L, 1 < x) (hR : ∀ x ∈ R, 1 < x) :
    AscentsAbove t (Splice L R) ↔
      AscentsAbove t L ∧ AscentsAbove t R ∧ (R = [] ∨ t < read R 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi ha
      have hp : i + 1 < (Splice L R).length := by simp; omega
      have hr := h i hp
      rw [read_splice_left (show i < L.length by omega), read_splice_left hi] at hr
      exact hr ha
    · intro i hi ha
      have hp : L.length + 1 + i + 1 < (Splice L R).length := by simp; omega
      have hr := h (L.length + 1 + i) hp
      rw [show L.length + 1 + i + 1 = L.length + 1 + (i + 1) by omega,
        read_splice_right, read_splice_right] at hr
      exact hr ha
    · by_cases hr : R = []
      · exact Or.inl hr
      · have hn : 0 < R.length := List.length_pos_iff.mpr hr
        have hc := h L.length (by simp; omega)
        have ha : 1 < read R 0 := hR _ (read_mem hn)
        rw [read_splice_min, show L.length + 1 = L.length + 1 + 0 by omega,
          read_splice_right] at hc
        exact Or.inr (hc ha)
  · rintro ⟨hl, hr, hfirst⟩ i hi ha
    rw [length_splice] at hi
    rcases lt_trichotomy (i + 1) L.length with hb | hb | hb
    · rw [read_splice_left (show i < L.length by omega), read_splice_left hb] at ha
      rw [read_splice_left hb]
      exact hl i hb ha
    · rw [hb, read_splice_min, read_splice_left (show i < L.length by omega)] at ha
      exact (not_lt_of_gt (hL _ (read_mem (by omega)))).elim ha
    · by_cases he : i = L.length
      · rw [he, show L.length + 1 = L.length + 1 + 0 by omega, read_splice_right]
        rcases hfirst with hnil | ht
        · simp [he, hnil] at hi
        · exact ht
      · have hir : L.length < i := by omega
        rw [read_splice_right' hir, read_splice_right' hb] at ha
        rw [read_splice_right' hb]
        have hs : i + 1 - (L.length + 1) = i - (L.length + 1) + 1 := by omega
        rw [hs] at ha ⊢
        exact hr _ (by omega) ha

theorem joinMin_ascentsAbove_iff {n : ℕ} (p : MinSplit n) (t : ℕ) :
    AscentsAbove t (joinMin p).val.val ↔
      AscentsAbove (cutRank p.leftLabels t) p.left.val.val ∧
      AscentsAbove (cutRank p.rightLabels t) p.right.val.val ∧
      (p.right.val.val = [] ∨ cutRank p.rightLabels t < read p.right.val.val 0) := by
  have h := restored_labels_gt_one p
  let R := restore p.rightLabels p.right.val
  have hnil : R.val = [] ↔ p.right.val.val = [] := by
    change p.right.val.val.map (label p.rightLabels) = [] ↔ _
    exact List.map_eq_nil_iff
  rw [joinMin_word, ascentsAbove_splice_iff t h.1 h.2,
    ascentsAbove_restore_iff, ascentsAbove_restore_iff]
  change (_ ∧ _ ∧ (R.val = [] ∨ t < read R.val 0)) ↔ _
  rw [hnil]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  by_cases he : p.right.val.val = []
  · simp [he]
  · have hm : read p.right.val.val 0 ∈ p.right.val.val := read_mem (List.length_pos_iff.mpr he)
    rw [read_restore_first p.right.val he, label_gt_iff ((standard_mem p.right.val).mp hm)]

theorem cutRank_upperLabels {n t : ℕ} (ht : t ≤ n + 1) :
    cutRank (upperLabels n) t = t - 1 := by
  have h : (upperLabels n).filter (· ≤ t) = upperLabels (t - 1) := by
    ext x
    simp only [Finset.mem_filter, mem_upperLabels]
    omega
  rw [cutRank, h, upperLabels, List.toFinset_card_of_nodup List.nodup_range', List.length_range']

end D5.S3.Combinatorics.Permutation.LinFu
