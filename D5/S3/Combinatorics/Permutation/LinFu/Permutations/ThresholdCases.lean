/- GID: D5/S3/Combinatorics/Permutation/LinFu/Permutations/ThresholdCases
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Permutations/ThresholdCases
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The local thresholds take their exact values in the split cases. -/

import D5.S3.Combinatorics.Permutation.LinFu.Permutations.SplitStatistics
import D5.S3.Combinatorics.Permutation.LinFu.Permutations.SplitThresholds

/-! The local thresholds take their exact values in the split cases. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu

private theorem rightLabels_eq_empty {n : ℕ} (p : MinSplit n) (h : p.right.val.val = []) :
    p.rightLabels = ∅ := by
  rw [← onLabels_toFinset (restore p.rightLabels p.right.val), (restore_eq_nil_iff _).mpr h]
  rfl

private theorem leftLabels_of_right_empty {n : ℕ} (p : MinSplit n) (h : p.right.val.val = []) :
    p.leftLabels = upperLabels n := by
  simpa only [rightLabels_eq_empty p h, Finset.union_empty] using p.union

theorem joinMin_rmaxAbove_of_right_empty {n t : ℕ} (p : MinSplit n) (h : p.right.val.val = [])
    (ht : t ≤ n + 1) :
    rmaxAbove t (joinMin p).val.val = rmaxAbove (t - 1) p.left.val.val + (if t = 0 then 1 else 0) := by
  have hcut : cutRank p.leftLabels t = t - 1 :=
    (congrArg (fun s => cutRank s t) (leftLabels_of_right_empty p h)).trans (cutRank_upperLabels ht)
  rw [joinMin_rmaxAbove, (restore_eq_nil_iff p.right.val).mpr h]
  simp [h, maxLabel, hcut, rmaxAbove, rightRecords]

theorem joinMin_rmaxAbove_of_right_nonempty {n t : ℕ} (p : MinSplit n)
    (h : p.right.val.val ≠ []) (ht : t ≤ maxLabel (restore p.rightLabels p.right.val).val) :
    rmaxAbove t (joinMin p).val.val =
      rmaxAbove (p.leftLabels.filter (· < maxLabel (restore p.rightLabels p.right.val).val)).card
        p.left.val.val + rmaxAbove (cutRank p.rightLabels t) p.right.val.val := by
  rw [joinMin_rmaxAbove, max_eq_right ht, shuffleCut_eq_card_lt p.right.val p.disjoint h]
  simp [h]

theorem joinMin_ascentsAbove_of_right_empty {n t : ℕ} (p : MinSplit n) (h : p.right.val.val = [])
    (ht : t ≤ n + 1) :
    AscentsAbove t (joinMin p).val.val ↔ AscentsAbove (t - 1) p.left.val.val := by
  have hcut : cutRank p.leftLabels t = t - 1 :=
    (congrArg (fun s => cutRank s t) (leftLabels_of_right_empty p h)).trans (cutRank_upperLabels ht)
  rw [joinMin_ascentsAbove_iff, hcut]
  simp [h, AscentsAbove]

theorem joinMin_ascentsAbove_of_right_nonempty {n t : ℕ} (p : MinSplit n) (h : p.right.val.val ≠ []) :
    AscentsAbove t (joinMin p).val.val ↔
      AscentsAbove (cutRank p.rightLabels t) p.right.val.val ∧
        cutRank p.rightLabels t < read p.right.val.val 0 := by
  rw [joinMin_ascentsAbove_iff]
  simp only [h, false_or]
  constructor
  · exact And.right
  · rintro ⟨ha, hfirst⟩
    refine ⟨(ascentsAbove_restore_iff p.left.val t).mp ?_, ha, hfirst⟩
    have hr : (restore p.rightLabels p.right.val).val ≠ [] := fun he => h ((restore_eq_nil_iff _).mp he)
    have hm : read p.right.val.val 0 ∈ p.right.val.val := read_mem (List.length_pos_iff.mpr h)
    have ht : t < read (restore p.rightLabels p.right.val).val 0 := by
      rw [read_restore_first p.right.val h]
      exact (label_gt_iff ((standard_mem p.right.val).mp hm) t).mpr hfirst
    intro i hi hAsc
    exact ht.trans (p.shuffle _ (read_mem (List.length_pos_iff.mpr hr)) i hi hAsc)

theorem maxLabel_right_gt_of_ascentsAbove {n t : ℕ} (p : MinSplit n) (h : p.right.val.val ≠ [])
    (hAsc : AscentsAbove t (joinMin p).val.val) :
    t < maxLabel (restore p.rightLabels p.right.val).val := by
  have hfirst := ((joinMin_ascentsAbove_of_right_nonempty p h).mp hAsc).2
  have hm : read p.right.val.val 0 ∈ p.right.val.val := read_mem (List.length_pos_iff.mpr h)
  have hr : (restore p.rightLabels p.right.val).val ≠ [] := fun he => h ((restore_eq_nil_iff _).mp he)
  have hrm : read (restore p.rightLabels p.right.val).val 0 ∈ (restore p.rightLabels p.right.val).val :=
    read_mem (List.length_pos_iff.mpr hr)
  apply lt_of_lt_of_le _ (le_maxLabel _ hrm)
  rw [read_restore_first p.right.val h]
  exact (label_gt_iff ((standard_mem p.right.val).mp hm) t).mpr hfirst

end D5.S3.Combinatorics.Permutation.LinFu
